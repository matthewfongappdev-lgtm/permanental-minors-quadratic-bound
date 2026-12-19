import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace P011

abbrev Binary (m : ℕ) := Matrix (Fin m) (Fin m) (Fin 2)

def minor {d : ℕ} (A : Binary (d + 1)) (i j : Fin (d + 1)) : ℕ :=
  ((A.map Fin.val).submatrix i.succAbove j.succAbove).permanent

def M : {m : ℕ} → Binary m → Finset ℕ
  | 0, _ => ∅
  | d + 1, A => (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).image
      (fun p => minor A p.1 p.2)

noncomputable def h (m : ℕ) : ℕ :=
  (Finset.univ : Finset (Binary m)).sup (fun A => (M A).card)

def k (m : ℕ) := Nat.clog 2 m
def n (m : ℕ) := m - (3 * k m + 5)

/-- Zero-based block starts x and r mark the middle and right blocks. -/
def Z (m : ℕ) : Binary m := Matrix.of fun u v =>
  let p := u.val
  let q := v.val
  let x := k m + 2
  let r := x + n m
  let B := 2 ^ k m
  if p = q ∨ (p < q ∧ (q < x ∨ r ≤ p)) ∨
    (0 < p ∧ p < x ∧ x ≤ q ∧ q < r ∧ (B + (q - x)).testBit (p - 1)) ∨
    (x ≤ p ∧ p < r ∧ r ≤ q ∧ q + 1 < m ∧
      (2 * B ^ 2 + (p - x)).testBit (m - 2 - q)) ∨
    (p + 1 = m ∧ q = 0) then 1 else 0

lemma log_bound (m r : ℕ) : 2^r * k m ≤ 2^r * r + m := by
  by_cases hkr : k m ≤ r
  · exact (Nat.mul_le_mul_left _ hkr).trans (Nat.le_add_right _ _)
  let s := k m - r - 1
  have e : k m = r + s + 1 := by unfold s; omega
  have hpow : 2^(r+s) < m := Nat.pow_lt_of_lt_clog (show r+s < k m by omega)
  rw [pow_add] at hpow
  have hs : s+1 ≤ 2^s := Nat.lt_pow_self (by decide : 1 < 2)
  rw [e, add_assoc, Nat.mul_add]
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left _ hs).trans hpow.le) _

lemma sizes (m : ℕ) (hm : 22 ≤ m) :
    3*k m + 7 ≤ m ∧ n m ≤ 2^k m := by
  constructor
  · have h₅ := log_bound m 5
    norm_num at h₅
    omega
  · exact (Nat.sub_le _ _).trans (Nat.le_pow_clog (by decide : 1 < 2) m)

def value (B i j : ℕ) := (B+i)*(2*B^2+j)

lemma row_lt {B i j u v : ℕ} (hi : i < B) (hj : j < B) (hu : i < u) :
    value B i j < value B u v := by
  unfold value
  have hprod := Nat.mul_lt_mul_of_pos_left hj (show 0 < B+i by omega)
  have hprod' := Nat.mul_le_mul_right B (show B+i ≤ 2*B by omega)
  calc
    _ < (B+(i+1))*(2*B^2+0) := by nlinarith
    _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)

/-- A set bit selects a connector. The subset records the intermediate
vertices in the complete ordered block, numbered from the outer end. -/
def routes (q w : ℕ) : Finset (Σ _ : ℕ, Finset ℕ) :=
  ((Finset.range w).filter fun t => q.testBit t).sigma fun t =>
    (Finset.range t).powerset

lemma digit_sum (q w : ℕ) (hq : q < 2^w) :
    (∑ t ∈ Finset.range w, if q.testBit t then 2^t else 0) = q := by
  induction w generalizing q with
  | zero => simp at hq; simp [hq]
  | succ w ih =>
    rw [pow_succ] at hq
    have e := ih (q/2) (by omega)
    rw [Finset.sum_range_succ']
    simp only [Nat.testBit_succ, pow_succ, Nat.testBit_zero, decide_eq_true_eq]
    have hs : (∑ t ∈ Finset.range w, if (q/2).testBit t then 2^t * 2 else 0) =
        q/2 * 2 := by
      refine Eq.trans ?_ (congrArg (fun z : ℕ => z * 2) e)
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      split <;> simp
    rw [hs, pow_zero]
    split <;> omega

lemma routes_card (q w : ℕ) (hq : q < 2^w) : (routes q w).card = q := by
  simp only [routes, Finset.card_sigma, Finset.card_powerset, Finset.card_range,
    Finset.sum_filter]
  exact digit_sum q w hq

def routePairs (m : ℕ) (i j : Fin (n m)) :=
  routes (2^k m + i.val) (k m + 1) ×ˢ
    routes (2*(2^k m)^2 + j.val) (2*k m + 2)

lemma routePairs_card (m : ℕ) (hm : 22 ≤ m) (i j : Fin (n m)) :
    (routePairs m i j).card = value (2^k m) i j := by
  have hi := i.isLt.trans_le (sizes m hm).2
  have hj := j.isLt.trans_le (sizes m hm).2
  have hB : 0 < 2^k m := by positivity
  unfold routePairs value
  rw [Finset.card_product, routes_card, routes_card]
  · rw [Nat.mul_comm 2 (k m), pow_add, pow_mul]
    nlinarith
  · rw [pow_succ]
    omega

lemma count_values (m : ℕ) (hm : 22 ≤ m)
    (H : ∀ i j : Fin (n m), i ≠ j → value (2^k m) i j ∈ M (Z m)) :
    n m * (n m - 1) ≤ (M (Z m)).card := by
  let S := (Finset.univ : Finset (Fin (n m))).offDiag
  let f := fun p : Fin (n m) × Fin (n m) => value (2^k m) p.1 p.2
  have small (i : Fin (n m)) := i.isLt.trans_le (sizes m hm).2
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨u,v⟩ e
    change value (2^k m) i j = value (2^k m) u v at e
    rcases lt_trichotomy i u with h | h | h
    · exact False.elim ((row_lt (v := v) (small i) (small j) h).ne e)
    · subst u
      unfold value at e
      have eq := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^k m + i.val) e
      have : j = v := Fin.ext (Nat.add_left_cancel eq)
      rw [this]
    · exact False.elim ((row_lt (v := j) (small u) (small v) h).ne e.symm)
  have sub : S.image f ⊆ M (Z m) := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    exact H _ _ (Finset.mem_offDiag.mp hp).2.2
  have hc := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at hc
  simpa [S, Finset.offDiag_card, Nat.mul_sub, pow_two] using hc

lemma minor_count {d : ℕ} (A : Binary (d+1)) (i j : Fin (d+1)) :
    minor A i j = (Finset.univ.filter fun σ : Equiv.Perm (Fin d) =>
      ∀ t, A (i.succAbove (σ t)) (j.succAbove t) = 1).card := by
  unfold minor Matrix.permanent
  conv_rhs => rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.submatrix_apply, Matrix.map_apply]
  split
  · rename_i h
    simp [h]
  · rename_i h
    push Not at h
    obtain ⟨t,ht⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by
      change (A (i.succAbove (σ t)) (j.succAbove t)).val = 0
      omega)

def complete {d : ℕ} (i j : Fin (d+1)) (σ : Equiv.Perm (Fin d)) :
    Equiv.Perm (Fin (d+1)) :=
  ((finSuccEquiv' i).trans (Equiv.optionCongr σ.symm)).trans (finSuccEquiv' j).symm

@[simp] lemma complete_at {d : ℕ} (i j : Fin (d+1)) (σ : Equiv.Perm (Fin d)) :
    complete i j σ i = j := by
  apply (finSuccEquiv' j).injective
  simp [complete]

lemma complete_edge {d : ℕ} (i j : Fin (d+1)) (σ : Equiv.Perm (Fin d)) (t : Fin d) :
    complete i j σ (i.succAbove t) = j.succAbove (σ.symm t) := by
  apply (finSuccEquiv' j).injective
  simp [complete]
  rfl

def matchings {m : ℕ} (A : Binary m) (i j : Fin m) :=
  Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
    π i = j ∧ ∀ u, u ≠ i → A u (π u) = 1

lemma minor_matchings {d : ℕ} (A : Binary (d+1)) (i j : Fin (d+1)) :
    minor A i j = (matchings A i j).card := by
  rw [minor_count]
  apply Finset.card_bij (fun σ _ => complete i j σ)
  · intro σ hσ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, complete_at .., ?_⟩
    intro u hu
    obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq hu
    rw [complete_edge]
    simpa using (Finset.mem_filter.mp hσ).2 (σ.symm t)
  · intro σ _ τ _ e
    have he : σ.symm = τ.symm := by
      apply Equiv.ext
      intro t
      apply Fin.succAbove_right_injective (p := j)
      rw [← complete_edge i, ← complete_edge i, e]
    exact congrArg Equiv.symm he
  · intro π hπ
    obtain ⟨hp,ha⟩ := (Finset.mem_filter.mp hπ).2
    let g : {u // u ≠ i} ≃ {v // v ≠ j} :=
      π.subtypeEquiv (by intro u; rw [← hp]; simp)
    let f := ((finSuccAboveEquiv i).trans g).trans (finSuccAboveEquiv j).symm
    have hf (t : Fin d) : j.succAbove (f t) = π (i.succAbove t) := by
      exact congrArg Subtype.val ((finSuccAboveEquiv j).apply_symm_apply
        (g (finSuccAboveEquiv i t)))
    refine ⟨f.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro t
      have ht := ha _ (i.succAbove_ne (f.symm t))
      rwa [← hf, f.apply_symm_apply] at ht
    · apply Equiv.ext
      intro u
      by_cases h : u = i
      · rw [h, complete_at, hp]
      obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq h
      rw [complete_edge]
      exact hf t

def middle (m : ℕ) (i : Fin (n m)) : Fin m :=
  ⟨k m + 2 + i.val, by have hi := i.isLt; unfold n at hi; omega⟩

lemma forced_connectors {m : ℕ} (hm : 22 ≤ m) (i j : Fin (n m)) (hne : i ≠ j)
    (π : Equiv.Perm (Fin m)) (hp : π ∈ matchings (Z m) (middle m i) (middle m j)) :
    let p := (π.symm (middle m i)).val
    let q := (π (middle m j)).val
    (0 < p ∧ p < k m + 2 ∧ (2^k m + i.val).testBit (p-1)) ∧
    (k m + 2 + n m ≤ q ∧ q + 1 < m ∧
      (2*(2^k m)^2 + j.val).testBit (m-2-q)) := by
  obtain ⟨he, ha⟩ := (Finset.mem_filter.mp hp).2
  have ne : middle m i ≠ middle m j := by
    intro e
    exact hne (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)))
  have np : π.symm (middle m i) ≠ middle m i := by
    intro e
    exact ne ((π.apply_symm_apply _).symm.trans ((congrArg π e).trans he))
  have nq : π (middle m j) ≠ middle m j := fun e => ne (π.injective (he.trans e.symm))
  have a := ha _ np
  rw [π.apply_symm_apply] at a
  have b := ha _ ne.symm
  have hi := i.isLt
  have hj := j.isLt
  have hs := (sizes m hm).1
  have hn : k m + 2 + n m + (2*k m + 3) = m := by unfold n; omega
  have hz : (0 : Fin 2) ≠ 1 := by decide
  simp only [Z, Matrix.of_apply, ite_eq_left_iff, hz, imp_false, not_not] at a b
  have ei : (middle m i).val = k m + 2 + i.val := rfl
  have ej : (middle m j).val = k m + 2 + j.val := rfl
  dsimp only
  constructor
  · rcases a with h|h|h|h|h
    · exact (np (Fin.ext h)).elim
    · omega
    · rw [show (middle m i).val - (k m + 2) = i.val by omega] at h
      exact ⟨h.1,h.2.1,h.2.2.2.2⟩
    · omega
    · omega
  · rcases b with h|h|h|h|h
    · exact (nq (Fin.ext h.symm)).elim
    · omega
    · omega
    · rw [show (middle m j).val - (k m + 2) = j.val by omega] at h
      exact h.2.2
    · omega

lemma forced_return {m : ℕ} (hm : 22 ≤ m) (i j : Fin (n m)) (hne : i ≠ j)
    (π : Equiv.Perm (Fin m)) (hp : π ∈ matchings (Z m) (middle m i) (middle m j)) :
    ∃ u : Fin m, u.val + 1 = m ∧ (π u).val = 0 := by
  have hq := (forced_connectors hm i j hne π hp).2.1
  have hi := i.isLt
  have hj := j.isLt
  have ei : (middle m i).val = k m + 2 + i.val := rfl
  have ej : (middle m j).val = k m + 2 + j.val := rfl
  let S := Finset.univ.filter fun u : Fin m => π u ≠ u
  have closed (v : Fin m) (hv : π v ≠ v) : π v ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => hv (π.injective e)⟩
  have hmem := closed (middle m j) (by omega)
  have hs : S.Nonempty := ⟨_,hmem⟩
  let u := S.max' hs
  have hu : π u ≠ u := (Finset.mem_filter.mp (S.max'_mem hs)).2
  have h1 : (π (middle m j)).val ≤ u.val := Finset.le_max' S _ hmem
  have h2 : (π u).val ≤ u.val := Finset.le_max' S _ (closed u hu)
  have a := (Finset.mem_filter.mp hp).2.2 u (by omega)
  have hz : (0 : Fin 2) ≠ 1 := by decide
  simp only [Z, Matrix.of_apply, ite_eq_left_iff, hz, imp_false, not_not] at a
  refine ⟨u, ?_⟩
  rcases a with h|h|h|h|h
  · exact (hu (Fin.ext h.symm)).elim
  · omega
  · omega
  · omega
  · exact h

def DeletionFormula (d : ℕ) : Prop :=
  ∀ i j : Fin (n (d+1)), i ≠ j →
    minor (Z (d+1)) (middle (d+1) i) (middle (d+1) j) =
      value (2^k (d+1)) i j

theorem bounds_of_deletion (m : ℕ) (hm : 22 ≤ m)
    (hd : ∀ d, m = d+1 → DeletionFormula d) :
    h m ≥ (M (Z m)).card ∧
    (M (Z m)).card ≥ n m * (n m - 1) ∧
    (n m : ℚ) * (n m - 1 : ℚ) ≥ (m : ℚ)^2 - (6 * (k m : ℚ) + 11) * m ∧
    (m : ℚ)^2 - (6 * (k m : ℚ) + 11) * m ≥
      (9999 / 10000 : ℚ) * m^2 - 107 * m := by
  refine ⟨Finset.le_sup (f := fun A : Binary m => (M A).card) (Finset.mem_univ (Z m)),
    count_values m hm ?_, ?_, ?_⟩
  · intro i j hij
    cases m with
    | zero => omega
    | succ d =>
      rw [← hd d rfl i j hij]
      exact Finset.mem_image.mpr
        ⟨(middle (d+1) i, middle (d+1) j), Finset.mem_univ _, rfl⟩
  · have hs := (sizes m hm).1
    unfold n
    rw [Nat.cast_sub (by omega : 3*k m + 5 ≤ m)]
    push_cast
    nlinarith [show (0 : ℚ) ≤ k m by positivity]
  · have hb := log_bound m 16
    norm_num at hb
    have hq : 60000*(k m : ℚ) ≤ 960000 + m := by
      exact_mod_cast (show 60000*k m ≤ 960000 + m by omega)
    nlinarith [mul_le_mul_of_nonneg_right hq (show (0 : ℚ) ≤ m by positivity)]

theorem sanity_exists : ∃ m : ℕ, 22 ≤ m ∧ ∃ A : Binary m, A = Z m :=
  ⟨22, le_rfl, Z 22, rfl⟩

lemma sanity_of_deletion (hd : DeletionFormula 21) :
    n 22 = 2 ∧ minor (Z 22) 7 8 = 65568 ∧ minor (Z 22) 8 7 = 67584 := by
  let i : Fin (n 22) := ⟨0, by decide⟩
  let j : Fin (n 22) := ⟨1, by decide⟩
  have a : middle 22 i = 7 := by decide +revert
  have b : middle 22 j = 8 := by decide +revert
  have ne : i ≠ j := by simp [i,j]
  refine ⟨by decide, ?_, ?_⟩
  · rw [← a, ← b, hd i j ne, show k (21+1) = 5 by decide]
    decide +revert
  · rw [← b, ← a, hd j i ne.symm, show k (21+1) = 5 by decide]
    decide +revert

-- Two increasing edges cannot cross the same cut if only one row can
-- return from above the cut. Count preimages of the lower interval.
lemma unique_crossing {m : ℕ} (π : Equiv.Perm (Fin m)) (c : ℕ)
    (b : Fin m) (back : ∀ z, c ≤ (z : Fin m).val → (π z).val < c → z = b)
    (u v : Fin m) (hu : u.val < c) (hv : v.val < c)
    (pu : c ≤ (π u).val) (pv : c ≤ (π v).val) : u = v := by
  classical
  by_contra ne
  let S := Finset.univ.filter fun z : Fin m => z.val < c
  have mem (z : Fin m) : z ∈ S ↔ z.val < c := by simp [S]
  have sub : S.image π.symm ⊆ insert b ((S.erase u).erase v) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have h : (π (π.symm y)).val < c := by simpa using (mem y).mp hy
    by_cases e : c ≤ (π.symm y).val
    · exact Finset.mem_insert.mpr (Or.inl (back _ e h))
    have nu : π.symm y ≠ u := by intro a; rw [a] at h; omega
    have nv : π.symm y ≠ v := by intro a; rw [a] at h; omega
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr
      ⟨nv, Finset.mem_erase.mpr ⟨nu, (mem _).mpr (by omega)⟩⟩))
  have hc := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  rw [Finset.card_image_of_injective _ π.symm.injective] at hc
  have a := Finset.card_erase_add_one ((mem u).mpr hu)
  have hv' : v ∈ S.erase u := Finset.mem_erase.mpr ⟨Ne.symm ne, (mem v).mpr hv⟩
  have d := Finset.card_erase_add_one hv'
  omega

def Step {m : ℕ} (S : Fin m → Prop) (a b p q i j u v : Fin m) : Prop :=
  (¬ S u ∧ v = u) ∨ (S u ∧ S v ∧
    ((u = b ∧ v = a) ∨ (u = p ∧ v = i) ∨ (u = i ∧ v = j) ∨
     (u = j ∧ v = q) ∨
     ((u < v ∧ v ≤ p ∨ q ≤ u ∧ u < v) ∧ ∀ z, S z → u < z → v ≤ z)))

set_option maxHeartbeats 1000000 in
lemma step_perm {m : ℕ} (S : Fin m → Prop) (a b p q i j : Fin m)
    (ap : a < p) (pi : p < i) (pj : p < j) (iq : i < q) (jq : j < q)
    (qb : q < b) (ne : i ≠ j)
    (sa : S a) (sb : S b) (sp : S p) (sq : S q) (si : S i) (sj : S j)
    (lim : ∀ z, S z → a ≤ z ∧ z ≤ b ∧ (z ≤ p ∨ q ≤ z ∨ z = i ∨ z = j)) :
    ∃ π : Equiv.Perm (Fin m), ∀ u, Step S a b p q i j u (π u) := by
  classical
  have total (u : Fin m) : ∃ v, Step S a b p q i j u v := by
    by_cases su : S u
    · by_cases e : u = b
      · exact ⟨a, .inr ⟨su,sa,.inl ⟨e,rfl⟩⟩⟩
      by_cases f : u = p
      · exact ⟨i, .inr ⟨su,si,.inr (.inl ⟨f,rfl⟩)⟩⟩
      by_cases g : u = i
      · exact ⟨j, .inr ⟨su,sj,.inr (.inr (.inl ⟨g,rfl⟩))⟩⟩
      by_cases h : u = j
      · exact ⟨q, .inr ⟨su,sq,.inr (.inr (.inr (.inl ⟨h,rfl⟩)))⟩⟩
      let T := Finset.univ.filter fun z => S z ∧ u < z
      have lu := lim u su
      have tm (z) : z ∈ T ↔ S z ∧ u < z := by simp [T]
      have ht : T.Nonempty := ⟨b,(tm b).mpr ⟨sb,by omega⟩⟩
      obtain ⟨sv,uv⟩ := (tm _).mp (T.min'_mem ht)
      have least (z) (sz : S z) (uz : u < z) := T.min'_le z ((tm z).mpr ⟨sz,uz⟩)
      refine ⟨_, .inr ⟨su,sv,.inr (.inr (.inr (.inr ⟨?_,least⟩)))⟩⟩
      by_cases up : u < p
      · exact .inl ⟨uv,least p sp up⟩
      · exact .inr ⟨by omega,uv⟩
    · exact ⟨u,.inl ⟨su,rfl⟩⟩
  choose f hf using total
  have inj : Function.Injective f := by
    intro u v e
    have hu := hf u
    rw [e] at hu
    rcases hu with ⟨nu,eu⟩|⟨su,sw,du⟩
    · rcases hf v with ⟨_,ev⟩|⟨_,sw,_⟩
      · exact eu.symm.trans ev
      · exact (nu (eu ▸ sw)).elim
    rcases hf v with ⟨nv,ev⟩|⟨sv,_,dv⟩
    · exact (nv (ev ▸ sw)).elim
    have lu := lim u su
    have lv := lim v sv
    rcases du with d|d|d|d|⟨d,l⟩ <;>
      rcases dv with t|t|t|t|⟨t,r⟩ <;> try omega
    have h1 := l v sv
    have h2 := r u su
    omega
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),hf⟩

lemma step_unique {m : ℕ} {S : Fin m → Prop} {a b p q i j u v w : Fin m}
    (pi : p < i) (pj : p < j) (iq : i < q) (jq : j < q)
    (qb : q ≤ b) (ne : i ≠ j) (vb : v ≤ b) (wb : w ≤ b)
    (hv : Step S a b p q i j u v) (hw : Step S a b p q i j u w) : v = w := by
  rcases hv with ⟨n,e⟩|⟨s,sv,d⟩
  · rcases hw with ⟨_,f⟩|⟨t,_⟩
    · exact e.trans f.symm
    · contradiction
  rcases hw with ⟨n,_⟩|⟨_,sw,t⟩
  · contradiction
  rcases d with d|d|d|d|⟨d,l⟩ <;>
    rcases t with t|t|t|t|⟨t,r⟩ <;> try omega
  have h1 := l w sw
  have h2 := r v sv
  omega

set_option maxHeartbeats 1200000 in
lemma matching_step {m : ℕ} (hm : 22 ≤ m) (i j : Fin (n m)) (hne : i ≠ j)
    (π : Equiv.Perm (Fin m)) (hp : π ∈ matchings (Z m) (middle m i) (middle m j))
    (b : Fin m) (hb : b.val + 1 = m) (u : Fin m) :
    Step (fun z => π z ≠ z) (π b) b (π.symm (middle m i)) (π (middle m j))
      (middle m i) (middle m j) u (π u) := by
  obtain ⟨he,ha⟩ := (Finset.mem_filter.mp hp).2
  by_cases hu : π u = u
  · exact .inl ⟨fun h => h hu,hu⟩
  refine .inr ⟨hu,fun h => hu (π.injective h),?_⟩
  by_cases ub : u = b
  · exact .inl ⟨ub,congrArg π ub⟩
  right
  by_cases up : u = π.symm (middle m i)
  · exact .inl ⟨up,by rw [up,π.apply_symm_apply]⟩
  right
  by_cases ui : u = middle m i
  · exact .inl ⟨ui,by rw [ui,he]⟩
  right
  by_cases uj : u = middle m j
  · exact .inl ⟨uj,congrArg π uj⟩
  right
  obtain ⟨hl,hr⟩ := forced_connectors hm i j hne π hp
  have ei : (middle m i).val = k m + 2 + i.val := rfl
  have ej : (middle m j).val = k m + 2 + j.val := rfl
  have hi := i.isLt
  have hj := j.isLt
  have edge (z : Fin m) (hz : z ≠ middle m i) (nb : z ≠ b) (nz : π z ≠ z) :
      z < π z ∧ (z.val < k m + 2 ∨ k m + 2 + n m ≤ (π z).val) := by
    have t := ha z hz
    have h0 : (0 : Fin 2) ≠ 1 := by decide
    simp only [Z, Matrix.of_apply, ite_eq_left_iff, h0, imp_false, not_not] at t
    rcases t with t|t|t|t|t <;> omega
  have cut (c : ℕ) (hc : c ≤ k m + 2 ∨ k m + 2 + n m ≤ c) :=
    unique_crossing π c b (by
      intro z hz hv
      by_contra nb
      have e := edge z (by intro e; subst z; omega) nb (by omega)
      omega)
  have eu := edge u ui ub hu
  have block : (π u).val < k m + 2 ∨ k m + 2 + n m ≤ u.val := by
    by_contra bad
    rcases eu.2 with l|r
    · exact up (cut (k m + 2) (.inl le_rfl) u _ l hl.2.1 (by omega)
        (by rw [π.apply_symm_apply]; omega))
    · exact uj (cut (k m + 2 + n m) (.inr le_rfl) u _ (by omega) (by omega) r hr.1)
  constructor
  · rcases block with l|r
    · left
      refine ⟨eu.1,?_⟩
      by_contra bad
      by_cases h : u < π.symm (middle m i)
      · exact up (cut ((π.symm (middle m i)).val+1) (.inl (by omega)) u _
          (by omega) (by omega) (by omega) (by rw [π.apply_symm_apply]; omega))
      · exact up (cut (u.val+1) (.inl (by omega)) u _ (by omega) (by omega)
          (by omega) (by rw [π.apply_symm_apply]; omega))
    · right
      refine ⟨?_,eu.1⟩
      by_contra bad
      exact uj (cut (u.val+1) (.inr (by omega)) u _ (by omega) (by omega)
        (by omega) (by omega))
  · intro z sz uz
    by_contra bad
    have ez := edge z (by omega) (by omega) sz
    have eq := cut (z.val+1) (by omega) u z (by omega) (by omega) (by omega) (by omega)
    omega

abbrev Route := Σ _ : ℕ, Finset ℕ

def record {m : ℕ} (π : Equiv.Perm (Fin m)) (t : ℕ) (f : ℕ → ℕ) : Route :=
  ⟨t,(Finset.range t).filter fun x => ∃ z : Fin m, z.val = f x ∧ π z ≠ z⟩

def encode {m : ℕ} (i j : Fin (n m)) (π : Equiv.Perm (Fin m)) :=
  (record π ((π.symm (middle m i)).val-1) (fun x => x+1),
   record π (m-2-(π (middle m j)).val) (fun x => m-2-x))

lemma encode_mem {m : ℕ} (hm : 22 ≤ m) (i j : Fin (n m)) (hne : i ≠ j)
    (π : Equiv.Perm (Fin m)) (hp : π ∈ matchings (Z m) (middle m i) (middle m j)) :
    encode i j π ∈ routePairs m i j := by
  obtain ⟨hl,hr⟩ := forced_connectors hm i j hne π hp
  have hs := (sizes m hm).1
  have hn : k m + 2 + n m + (2*k m + 3) = m := by unfold n; omega
  simp only [encode, record, routePairs, routes, Finset.mem_product, Finset.mem_sigma,
    Finset.mem_filter, Finset.mem_range, Finset.mem_powerset]
  exact ⟨⟨⟨by omega,hl.2.2⟩,Finset.filter_subset ..⟩,
    ⟨⟨by omega,hr.2.2⟩,Finset.filter_subset ..⟩⟩

def active {m : ℕ} (i j : Fin (n m)) (r : Route × Route) (u : Fin m) : Prop :=
  u.val = 0 ∨ u.val + 1 = m ∨ u = middle m i ∨ u = middle m j ∨
  u.val = r.1.1+1 ∨ u.val = m-2-r.2.1 ∨
  (0 < u.val ∧ u.val-1 ∈ r.1.2) ∨ (u.val+1 < m ∧ m-2-u.val ∈ r.2.2)

set_option maxHeartbeats 1200000 in
lemma active_encode {m : ℕ} (hm : 22 ≤ m) (i j : Fin (n m)) (hne : i ≠ j)
    (π : Equiv.Perm (Fin m)) (hp : π ∈ matchings (Z m) (middle m i) (middle m j)) :
    active i j (encode i j π) = fun u => π u ≠ u := by
  obtain ⟨b,hb,ha⟩ := forced_return hm i j hne π hp
  obtain ⟨hl,hr⟩ := forced_connectors hm i j hne π hp
  have ei : (middle m i).val = k m + 2 + i.val := rfl
  have ej : (middle m j).val = k m + 2 + j.val := rfl
  have hj := j.isLt
  have ne : middle m i ≠ middle m j := by
    intro e
    exact hne (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)))
  have he := (Finset.mem_filter.mp hp).2.1
  funext u
  apply propext
  simp only [active, encode, record, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h fixed
    rcases h with h|h|h|h|h|h|⟨_,_,z,hz,nz⟩|⟨_,_,z,hz,nz⟩
    · exact (show b ≠ u by omega) (π.injective (by omega))
    · rw [show u = b by omega] at fixed; omega
    · subst u; exact ne (fixed.symm.trans he)
    · subst u; exact ne (π.injective (he.trans fixed.symm))
    · have e : u = π.symm (middle m i) := by omega
      rw [e, π.apply_symm_apply] at fixed
      omega
    · have e : u = π (middle m j) := by omega
      exact (show u ≠ middle m j by omega) (π.injective (fixed.trans e))
    · exact nz (by rwa [show z = u by omega])
    · exact nz (by rwa [show z = u by omega])
  · intro h
    have st := matching_step hm i j hne π hp b hb u
    rcases st with ⟨no,_⟩|⟨_,_,d⟩
    · contradiction
    rcases d with d|d|d|d|⟨d,_⟩
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (.inr (.inr (.inl (by omega)))))
    · exact .inr (.inr (.inl d.1))
    · exact .inr (.inr (.inr (.inl d.1)))
    by_cases e : u.val = 0
    · exact .inl e
    right; right; right; right; right
    by_cases f : u.val = (π (middle m j)).val
    · exact .inl (by omega)
    right
    rcases d with l|r
    · exact .inl ⟨by omega,by omega,u,by omega,h⟩
    · exact .inr ⟨by omega,by omega,u,by omega,h⟩

set_option maxHeartbeats 1000000 in
lemma encode_inj {m : ℕ} (hm : 22 ≤ m) (i j : Fin (n m)) (hne : i ≠ j)
    (π τ : Equiv.Perm (Fin m)) (hp : π ∈ matchings (Z m) (middle m i) (middle m j))
    (ht : τ ∈ matchings (Z m) (middle m i) (middle m j))
    (e : encode i j π = encode i j τ) : π = τ := by
  obtain ⟨b,hb,ha⟩ := forced_return hm i j hne π hp
  obtain ⟨c,hc,hd⟩ := forced_return hm i j hne τ ht
  obtain ⟨hl,hr⟩ := forced_connectors hm i j hne π hp
  obtain ⟨hl',hr'⟩ := forced_connectors hm i j hne τ ht
  have ei : (middle m i).val = k m + 2 + i.val := rfl
  have ej : (middle m j).val = k m + 2 + j.val := rfl
  have hi := i.isLt
  have hj := j.isLt
  have ne : middle m i ≠ middle m j := by
    intro eq
    exact hne (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))
  have ep := congrArg (fun r : Route × Route => r.1.1) e
  have eq := congrArg (fun r : Route × Route => r.2.1) e
  simp only [encode, record] at ep eq
  apply Equiv.ext
  intro u
  have t := matching_step hm i j hne τ ht c hc u
  rw [← active_encode hm i j hne τ ht, ← e, active_encode hm i j hne π hp,
    show τ c = π b by omega, show c = b by omega,
    show τ.symm (middle m i) = π.symm (middle m i) by omega,
    show τ (middle m j) = π (middle m j) by omega] at t
  exact step_unique (by omega) (by omega) (by omega) (by omega) (by omega)
    ne (by omega) (by omega) (matching_step hm i j hne π hp b hb u) t

set_option maxHeartbeats 2000000 in
lemma encode_surj {m : ℕ} (hm : 22 ≤ m) (i j : Fin (n m)) (hne : i ≠ j)
    (r : Route × Route) (hr : r ∈ routePairs m i j) :
    ∃ π ∈ matchings (Z m) (middle m i) (middle m j), encode i j π = r := by
  rcases r with ⟨⟨l,L⟩,⟨t,T⟩⟩
  simp only [routePairs, routes, Finset.mem_product, Finset.mem_sigma, Finset.mem_filter,
    Finset.mem_range, Finset.mem_powerset] at hr
  obtain ⟨⟨⟨hl,bl⟩,sl⟩,⟨⟨ht,bt⟩,st⟩⟩ := hr
  have ls (x) (hx : x ∈ L) := Finset.mem_range.mp (sl hx)
  have ts (x) (hx : x ∈ T) := Finset.mem_range.mp (st hx)
  have hs := (sizes m hm).1
  have hn : k m + 2 + n m + (2*k m + 3) = m := by unfold n; omega
  have ei : (middle m i).val = k m + 2 + i.val := rfl
  have ej : (middle m j).val = k m + 2 + j.val := rfl
  have hi := i.isLt
  have hj := j.isLt
  have ne : middle m i ≠ middle m j := by
    intro eq
    exact hne (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨m-1,by omega⟩
  let p : Fin m := ⟨l+1,by omega⟩
  let q : Fin m := ⟨m-2-t,by omega⟩
  have ea : a.val = 0 := rfl
  have eb : b.val = m-1 := rfl
  have ep : p.val = l+1 := rfl
  have eq : q.val = m-2-t := rfl
  let S := active i j (⟨l,L⟩,⟨t,T⟩)
  have sa : S a := .inl ea
  have sb : S b := .inr (.inl (by omega))
  have si : S (middle m i) := .inr (.inr (.inl rfl))
  have sj : S (middle m j) := .inr (.inr (.inr (.inl rfl)))
  have sp : S p := .inr (.inr (.inr (.inr (.inl ep))))
  have sq : S q := .inr (.inr (.inr (.inr (.inr (.inl eq)))))
  have lim (z) (sz : S z) : a ≤ z ∧ z ≤ b ∧
      (z ≤ p ∨ q ≤ z ∨ z = middle m i ∨ z = middle m j) := by
    simp only [S,active] at sz
    rcases sz with s|s|s|s|s|s|s|s
    all_goals first | omega | (have h := ls _ s.2; omega) | (have h := ts _ s.2; omega)
  obtain ⟨π,hπ⟩ := step_perm S a b p q (middle m i) (middle m j)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ne sa sb sp sq si sj lim
  have atStep (u v) (d : Step S a b p q (middle m i) (middle m j) u v) : π u = v :=
    step_unique (by omega) (by omega) (by omega) (by omega) (by omega)
      ne (by omega) (by omega) (hπ u) d
  have e1 := atStep p (middle m i) (.inr ⟨sp,si,.inr (.inl ⟨rfl,rfl⟩)⟩)
  have e2 := atStep (middle m i) (middle m j)
    (.inr ⟨si,sj,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩)
  have e3 := atStep (middle m j) q
    (.inr ⟨sj,sq,.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))⟩)
  refine ⟨π,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e2,?_⟩,?_⟩
  · intro u hu
    simp only [Z, Matrix.of_apply, ite_eq_left_iff, show (0 : Fin 2) ≠ 1 by decide,
      imp_false, not_not]
    rcases hπ u with ⟨_,e⟩|⟨_,_,d|d|d|d|⟨d,_⟩⟩
    · exact .inl (by omega)
    · right; right; right; right; omega
    · right; right; left
      refine ⟨by omega,by omega,by omega,by omega,?_⟩
      rwa [show (π u).val - (k m + 2) = i.val by omega, show u.val-1 = l by omega]
    · exact (hu d.1).elim
    · right; right; right; left
      refine ⟨by omega,by omega,by omega,by omega,?_⟩
      rwa [show u.val - (k m + 2) = j.val by omega, show m-2-(π u).val = t by omega]
    · right; left; omega
  · have moved (z) : π z ≠ z ↔ S z := by
      rcases hπ z with ⟨n,e⟩|⟨s,_,d⟩
      · simp [n,e]
      · exact iff_of_true (by rcases d with d|d|d|d|⟨d,_⟩ <;> omega) s
    unfold encode
    rw [show π.symm (middle m i) = p by rw [← e1,π.symm_apply_apply], e3,
      show p.val-1 = l by omega, show m-2-q.val = t by omega]
    apply Prod.ext
    · suffices ((Finset.range l).filter fun x => ∃ z : Fin m,
          z.val = x+1 ∧ π z ≠ z) = L by
        exact congrArg (fun U : Finset ℕ => (⟨l,U⟩ : Route)) this
      ext x
      simp only [Finset.mem_filter,Finset.mem_range,moved]
      constructor
      · rintro ⟨hx,z,hz,sz⟩
        simp only [S,active] at sz
        rw [show x = z.val-1 by omega]
        rcases sz with s|s|s|s|s|s|s|s
        all_goals first | exact s.2 | (exfalso; omega) | (have h := ts _ s.2; exfalso; omega)
      · intro hx
        have h := ls _ hx
        refine ⟨h,⟨x+1,by omega⟩,rfl,?_⟩
        simp only [S,active,Nat.add_sub_cancel]
        right; right; right; right; right; right; left
        exact ⟨by omega,hx⟩
    · suffices ((Finset.range t).filter fun x => ∃ z : Fin m,
          z.val = m-2-x ∧ π z ≠ z) = T by
        exact congrArg (fun U : Finset ℕ => (⟨t,U⟩ : Route)) this
      ext x
      simp only [Finset.mem_filter,Finset.mem_range,moved]
      constructor
      · rintro ⟨hx,z,hz,sz⟩
        simp only [S,active] at sz
        rw [show x = m-2-z.val by omega]
        rcases sz with s|s|s|s|s|s|s|s
        all_goals first | exact s.2 | (exfalso; omega) | (have h := ls _ s.2; exfalso; omega)
      · intro hx
        have h := ts _ hx
        refine ⟨h,⟨m-2-x,by omega⟩,rfl,?_⟩
        simp only [S,active]
        right; right; right; right; right; right; right
        exact ⟨by omega,by rwa [show m-2-(m-2-x) = x by omega]⟩

lemma deletion_formula (d : ℕ) (hm : 22 ≤ d+1) : DeletionFormula d := by
  intro i j hij
  rw [minor_matchings, ← routePairs_card _ hm i j]
  apply Finset.card_bij (fun π _ => encode i j π)
  · exact encode_mem hm i j hij
  · intro π hp τ ht e
    exact encode_inj hm i j hij π τ hp ht e
  · intro r hr
    obtain ⟨π,hp,e⟩ := encode_surj hm i j hij r hr
    exact ⟨π,hp,e⟩

theorem main_theorem (m : ℕ) (hm : 22 ≤ m) :
    h m ≥ (M (Z m)).card ∧
    (M (Z m)).card ≥ n m * (n m - 1) ∧
    (n m : ℚ) * (n m - 1 : ℚ) ≥ (m : ℚ)^2 - (6 * (k m : ℚ) + 11) * m ∧
    (m : ℚ)^2 - (6 * (k m : ℚ) + 11) * m ≥
      (9999 / 10000 : ℚ) * m^2 - 107 * m := by
  apply bounds_of_deletion m hm
  intro d e
  exact deletion_formula d (by omega)

theorem sanity_22 : n 22 = 2 ∧ minor (Z 22) 7 8 = 65568 ∧
    minor (Z 22) 8 7 = 67584 := by
  apply sanity_of_deletion
  exact deletion_formula 21 le_rfl

def choices (A : Binary 22) (i j : Fin 22) (c : Fin 21) :=
  Finset.univ.filter fun r : Fin 21 => A (i.succAbove r) (j.succAbove c) = 1

def tally (E : Fin 21 → Finset (Fin 21)) : ℕ → Finset (Fin 21) → ℕ
  | 0, _ => 1
  | t+1, S => if h : t < 21 then
      ∑ r ∈ E ⟨t,h⟩ ∩ S, tally E t (S.erase r)
    else 0

def extensions (E : Fin 21 → Finset (Fin 21)) (t : ℕ) (f : Equiv.Perm (Fin 21)) :=
  Finset.univ.filter fun g : Equiv.Perm (Fin 21) =>
    ∀ c, if c.val < t then g c ∈ E c else g c = f c

set_option maxHeartbeats 1200000 in
lemma tally_spec (E : Fin 21 → Finset (Fin 21)) (t : ℕ) (ht : t ≤ 21)
    (f : Equiv.Perm (Fin 21)) (S : Finset (Fin 21))
    (hs : ∀ r, r ∈ S ↔ (f.symm r).val < t) :
    (extensions E t f).card = tally E t S := by
  induction t generalizing f S with
  | zero =>
    have e : extensions E 0 f = {f} := by
      ext g
      simp [extensions, Equiv.ext_iff]
    rw [e, Finset.card_singleton, tally]
  | succ t ih =>
    let c : Fin 21 := ⟨t,by omega⟩
    have hc : c.val = t := rfl
    rw [tally, dite_eq_left (show t < 21 by omega)]
    have maps : Set.MapsTo (fun g : Equiv.Perm (Fin 21) => g c)
        (extensions E (t+1) f : Set _) (↑(E c ∩ S) : Set _) := by
      intro g hg
      have a := (Finset.mem_filter.mp hg).2
      refine Finset.mem_inter.mpr ⟨by simpa [hc] using a c, (hs _).mpr ?_⟩
      by_contra h
      have b := a (f.symm (g c))
      change ¬ (f.symm (g c)).val < t+1 at h
      rw [ite_eq_right h, f.apply_symm_apply] at b
      have := g.injective b
      omega
    rw [Finset.card_eq_sum_card_fiberwise maps]
    apply Finset.sum_congr rfl
    intro r hr
    obtain ⟨er,sr⟩ := Finset.mem_inter.mp hr
    have lt := (hs r).mp sr
    let p := (Equiv.swap c (f.symm r)).trans f
    have pc : p c = r := by simp [p]
    have fixed (x : Fin 21) (hx : t < x.val) : p x = f x := by
      exact congrArg f (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
    have sp (x) : x ∈ S.erase r ↔ (p.symm x).val < t := by
      rw [Finset.mem_erase, hs]
      have eq : x = r ↔ p.symm x = c := by rw [p.symm_apply_eq, pc]
      by_cases h : t < (p.symm x).val
      · have a := fixed _ h
        rw [p.apply_symm_apply] at a
        have b : f.symm x = p.symm x := f.symm_apply_eq.mpr a
        omega
      by_cases h' : t < (f.symm x).val
      · have a := fixed _ h'
        rw [f.apply_symm_apply] at a
        have b : p.symm x = f.symm x := p.symm_apply_eq.mpr a.symm
        omega
      omega
    rw [← ih (by omega) p _ sp]
    apply congrArg Finset.card
    ext g
    simp only [Finset.mem_filter,extensions,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨a,b⟩ x
      split
      · simpa [show x.val < t+1 by omega] using a x
      by_cases e : x = c
      · rw [e,pc,b]
      rw [fixed x (by omega)]
      simpa [show ¬ x.val < t+1 by omega] using a x
    · intro a
      have b : g c = r := by simpa [hc,pc] using a c
      refine ⟨fun x => ?_,b⟩
      split
      · by_cases e : x = c
        · rwa [e,b]
        simpa [show x.val < t by omega] using a x
      simpa [show ¬ x.val < t by omega,fixed x (by omega)] using a x

lemma minor_tally (A : Binary 22) (i j : Fin 22) :
    minor A i j = tally (choices A i j) 21 Finset.univ := by
  rw [minor_count, ← tally_spec _ _ le_rfl (Equiv.refl _) _ (by simp)]
  simp [extensions,choices]

def revChoices (A : Binary 22) (i j : Fin 22) (c : Fin 21) :=
  choices A i j c.rev

lemma minor_rev (A : Binary 22) (i j : Fin 22) :
    minor A i j = tally (revChoices A i j) 21 Finset.univ := by
  rw [minor_count, ← tally_spec _ _ le_rfl (Equiv.refl _) _ (by simp)]
  let e : Equiv.Perm (Fin 21) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  apply Finset.card_bij' (fun f _ => e.trans f) (fun f _ => e.trans f)
  · intro f hf
    simp [extensions,revChoices,choices,e]
    exact fun x => (Finset.mem_filter.mp hf).2 x.rev
  · intro f hf
    simp [extensions,revChoices,choices] at hf
    simp [e]
    exact fun x => by simpa using hf x.rev
  all_goals intro f _; ext x; simp [e]

def rows (b : ℕ) : Finset (Fin 21) :=
  Finset.univ.filter fun r => b.testBit r.val

def maskTally (E : Fin 21 → Finset (Fin 21)) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | t+1, b => if h : t < 21 then
      ∑ r ∈ E ⟨t,h⟩ ∩ rows b, maskTally E t (b ^^^ 2^r.val)
    else 0

lemma mask_eq (E : Fin 21 → Finset (Fin 21)) (t b : ℕ) :
    tally E t (rows b) = maskTally E t b := by
  induction t generalizing b with
  | zero => rfl
  | succ t ih =>
    rw [tally, maskTally]
    split
    · apply Finset.sum_congr rfl
      intro r hr
      rw [← ih]
      have h : b.testBit r.val = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hr).2).2
      apply congrArg (tally E t)
      ext x
      by_cases hx : x = r
      · subst x
        simp [rows,Nat.testBit_xor,Nat.testBit_two_pow,h]
      have ne : r.val ≠ x.val := fun e => hx (Fin.ext e.symm)
      simp [rows,Nat.testBit_xor,Nat.testBit_two_pow,ne,hx]
    · rfl

lemma minor_mask (A : Binary 22) (i j : Fin 22) :
    minor A i j = maskTally (revChoices A i j) 21 2097151 := by
  rw [minor_rev, ← mask_eq, show rows 2097151 = Finset.univ by decide]

-- sanity_count ((M (Z 22)).card = 118) was removed by Matthew's decision on 16 Dec 2026:
-- it is a Python-computed check, not part of main_theorem, and is not claimed as formally verified.

theorem sanity_boundary : n 32 * (n 32 - 1) = 132 ∧
    n 33 * (n 33 - 1) = 90 := by decide

end P011
