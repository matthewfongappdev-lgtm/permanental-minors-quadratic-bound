import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Nat.Dist
import Problems.P011

namespace P020

/-- Tridiagonal band with three extra entries, indexed from zero. -/
def T (m : ℕ) : P011.Binary m := Matrix.of fun i j =>
  if Nat.dist i.val j.val ≤ 1 ∨ (i.val = 0 ∧ j.val = 2) ∨
      (i.val = 1 ∧ j.val = 3) ∨ (i.val = 0 ∧ j.val = m - 1)
  then 1 else 0

def A (m : ℕ) : P011.Binary m :=
  if m ≤ 46 then T m else P011.Z m

def B (m : ℕ) : ℕ := max (2 * m - 3) ((m - 1)^2 / 4 + 2)

lemma large (m : ℕ) (hm : 47 ≤ m) :
    1 + B m ≤ (P011.M (A m)).card := by
  rw [A, ite_eq_right (by omega)]
  refine le_trans ?_ (P011.main_theorem m (by omega)).2.1
  have hk : 6 * P011.k m + 11 ≤ m := by
    by_cases h : P011.k m ≤ 6
    · omega
    have p : 2^(P011.k m - 1) < m :=
      Nat.pow_lt_of_lt_clog (show P011.k m - 1 < P011.k m by omega)
    have aux (s : ℕ) : 6*s + 52 ≤ 2^(6+s) := by
      induction s with
      | zero => decide
      | succ s ih => rw [← add_assoc, pow_succ]; omega
    have q := aux (P011.k m - 7)
    rw [show 6 + (P011.k m - 7) = P011.k m - 1 by omega] at q
    omega
  have hn : m + 1 ≤ 2 * P011.n m := by unfold P011.n; omega
  have hp := Nat.mul_le_mul hn (show m - 1 ≤ 2 * (P011.n m - 1) by omega)
  have he : m - 1 + 1 = m := by omega
  have hq : (m-1)^2 + 12 ≤ 4 * (P011.n m * (P011.n m - 1)) := by
    nlinarith [congrArg (fun x => x * (m-1)) he]
  have hl : 8*m ≤ (m-1)^2 := by nlinarith [Nat.mul_le_mul_right (m-1) (show 46 ≤ m-1 by omega)]
  unfold B
  omega

lemma admissible_order : ∃ m : ℕ, 5 ≤ m ∧ Nonempty (P011.Binary m) :=
  ⟨5, le_rfl, ⟨A 5⟩⟩

set_option maxHeartbeats 2000000 in
lemma values_five : P011.M (A 5) = Finset.Icc 1 8 := by decide +kernel

lemma counts_five : B 5 = 7 ∧ (P011.M (A 5)).card = 8 := by
  rw [values_five, Nat.card_Icc]
  decide

set_option maxHeartbeats 4000000 in
lemma counts_six : B 6 = 9 ∧ (P011.M (A 6)).card = 11 := by decide +kernel

open Equiv.Perm

lemma expand {n : ℕ} (X : Matrix (Fin (n+2)) (Fin (n+2)) ℕ) :
    X.permanent = ∑ i, X i 0 *
      (X.submatrix i.succAbove Fin.succ).permanent := by
  unfold Matrix.permanent
  rw [← (decomposeFin' (n := n)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.prod_univ_succ, decomposeFin'_symm, decomposeFin'Symm_zero,
    decomposeFin'Symm_succ, Matrix.submatrix_apply, Finset.mul_sum]

def skip (i k : ℕ) := if k < i then k else k+1

def entry (m r c : ℕ) : ℕ :=
  if r ≤ c+1 ∧ (c ≤ r+1 ∨ (r = 0 ∧ c = 2) ∨
    (r = 1 ∧ c = 3) ∨ (r = 0 ∧ c = m-1)) then 1 else 0

def row (i k a b x : ℕ) := if x = 0 then a else if x = 1 then b else skip i (k+x)

def block (m i j k a b n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun x y => entry m (row i k a b x.val) (skip j (k+y.val))

lemma dropRow (m i j k a b n : ℕ) (p : Fin (n+3)) (hp : p.val ≤ 2) :
    (block m i j k a b (n+3)).submatrix p.succAbove Fin.succ =
      block m i j (k+1) (if p.val = 0 then b else a)
        (if p.val = 2 then b else skip i (k+2)) (n+2) := by
  ext x y
  simp only [block, Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ,
    show k + y.val.succ = k+1+y.val by omega]
  congr 1
  unfold row Fin.succAbove
  simp only [Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;>
    first | rfl | omega | (congr 1; omega)

def dead (a c : ℕ) := 0 < a ∧ 3 < c ∧ a+1 < c
instance (a c : ℕ) : Decidable (dead a c) := by unfold dead; infer_instance

lemma deadRow (m i j k a b n : ℕ)
    (h : dead a (skip j k) ∨ dead b (skip j k)) :
    (block m i j k a b (n+3)).permanent = 0 := by
  have zero (u : ℕ) (hu : dead u (skip j k)) (y : Fin (n+3)) :
      entry m u (skip j (k+y.val)) = 0 := by
    unfold dead skip at hu
    unfold entry skip
    split_ifs at * <;> omega
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  apply Finset.sum_eq_zero
  intro σ _
  rcases h with ha | hb
  · apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n+3)))
    exact zero a ha (σ 0)
  · apply Finset.prod_eq_zero (Finset.mem_univ (Fin.succ (0 : Fin (n+2))))
    exact zero b hb (σ _)

def calcD (m i j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, k, a, b =>
    entry m a (skip j k) * entry m b (skip j (k+1)) +
    entry m b (skip j k) * entry m a (skip j (k+1))
  | n+1, k, a, b =>
    let c := skip j k
    if dead a c ∨ dead b c then 0 else
    let d := skip i (k+2)
    (if entry m a c = 0 then 0 else calcD m i j n (k+1) b d) +
    (if entry m b c = 0 then 0 else calcD m i j n (k+1) a d) +
    (if entry m d c = 0 then 0 else calcD m i j n (k+1) a b)

lemma factor (m r c x : ℕ) :
    entry m r c * x = if entry m r c = 0 then 0 else x := by
  unfold entry
  split <;> simp

lemma correct (m i j n k a b : ℕ) :
    (block m i j k a b (n+2)).permanent = calcD m i j n k a b := by
  induction n generalizing k a b with
  | zero =>
    letI : Subsingleton (Fin (0+1)) := ⟨by intros; omega⟩
    rw [expand, Fin.sum_univ_two, Matrix.permanent_eq_elem_of_subsingleton _ 0, Matrix.permanent_eq_elem_of_subsingleton _ 0]
    simp [block, row, Fin.succAbove, calcD]
  | succ n ih =>
    rw [calcD]
    dsimp only
    split
    · exact deadRow _ _ _ _ _ _ _ (by assumption)
    rw [expand, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have tail (x : Fin n) :
        block m i j k a b (n+3) x.succ.succ.succ 0 = 0 := by
      simp [block, row, entry, skip]
      split_ifs <;> omega
    simp only [tail, zero_mul, Finset.sum_const_zero, add_zero]
    rw [dropRow _ _ _ _ _ _ _ _ (by simp), dropRow _ _ _ _ _ _ _ _ (by simp),
      dropRow _ _ _ _ _ _ _ _ (by simp only [Fin.val_succ, Fin.val_zero]; omega), ih, ih, ih]
    simp only [block, Matrix.of_apply, Fin.val_succ, Fin.val_zero, row, Nat.add_zero,
      Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, factor, calcD, add_assoc]

lemma asMinor (n : ℕ) (i j : Fin (n+3)) :
    P011.minor (T (n+3)) i j =
      calcD (n+3) i.val j.val n 0 (skip i.val 0) (skip i.val 1) := by
  rw [← correct]
  unfold P011.minor
  congr 1
  ext x y
  have aux (p : Fin (n+3)) (z : Fin (n+2)) :
      (p.succAbove z).val = skip p.val z.val := by
    simp [Fin.succAbove, skip, Fin.lt_def, apply_ite Fin.val]
  simp only [Matrix.submatrix_apply, Matrix.map_apply, T, Matrix.of_apply, aux,
    block, Nat.zero_add]
  have e : row i.val 0 (skip i.val 0) (skip i.val 1) x.val = skip i.val x.val := by
    unfold row
    split_ifs <;> simp_all
  rw [e]
  unfold entry Nat.dist
  split_ifs <;> first | rfl | omega

def verify (n hi : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, lo => decide (lo ≤ hi)
  | t+1, code, lo =>
    let i := code / 64 % 64
    let j := code % 64
    let v := calcD (n+3) i j n 0 (skip i 0) (skip i 1)
    decide (i < n+3) && decide (j < n+3) && decide (lo < v) &&
      verify n hi t (code / 4096) v

lemma sound (n hi t code lo q : ℕ) (h : verify n hi t code lo = true)
    (hq : q ≤ ((P011.M (T (n+3))).filter (hi < ·)).card) :
    q + t ≤ ((P011.M (T (n+3))).filter (lo < ·)).card := by
  induction t generalizing code lo with
  | zero =>
    simp only [verify, decide_eq_true_eq] at h
    apply le_trans hq
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, h.trans_lt hx.2⟩
  | succ t ih =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hr,hj⟩,hv⟩,ht⟩ := h
    let i : Fin (n+3) := ⟨_,hr⟩
    let j : Fin (n+3) := ⟨_,hj⟩
    let v := P011.minor (T (n+3)) i j
    have hv' : lo < v := by unfold v; rw [asMinor]; exact hv
    have ht' : verify n hi t (code / 4096) v = true := by unfold v; rw [asMinor]; exact ht
    rw [Nat.add_succ]
    apply Nat.succ_le_of_lt
    apply lt_of_le_of_lt (ih _ _ ht')
    apply Finset.card_lt_card
    constructor
    · intro x hx
      simp only [Finset.mem_filter] at *
      exact ⟨hx.1, hv'.trans hx.2⟩
    · intro bad
      have mem : v ∈ P011.M (T (n+3)) := by
        rw [P011.M]
        exact Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩
      exact (lt_irrefl v) (Finset.mem_filter.mp (bad (Finset.mem_filter.mpr ⟨mem,hv'⟩))).2

set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
-- Each base-4096 digit encodes one deletion pair as 64 * row + column.
-- Blocks are listed from largest to smallest, each checked in increasing order.
set_option Elab.async false
lemma m7part0 : verify 4 12 12 2118350883909011650207551689485702738239558 0 = true := by decide +kernel
lemma bound7 : 1 + B 7 ≤ (P011.M (T 7)).card :=
  le_trans (sound 4 12 12 _ 0 0 m7part0 (Nat.zero_le _)) (Finset.card_filter_le _ _)

lemma m8part0 : verify 5 22 15 121620689978655394627063644408370396640021502433439943 0 = true := by decide +kernel
lemma bound8 : 1 + B 8 ≤ (P011.M (T 8)).card :=
  le_trans (sound 5 22 15 _ 0 0 m8part0 (Nat.zero_le _)) (Finset.card_filter_le _ _)

lemma m9part0 : verify 6 32 19 20549243751842832157991139240186557103800265625375174997238357197000 0 = true := by decide +kernel
lemma bound9 : 1 + B 9 ≤ (P011.M (T 9)).card :=
  le_trans (sound 6 32 19 _ 0 0 m9part0 (Nat.zero_le _)) (Finset.card_filter_le _ _)

lemma m10part20 : verify 7 36 3 6560960901 33 = true := by decide +kernel
lemma m10part0 : verify 7 33 20 140643738017412181061358128374878909413546435421393763274732924407156937 0 = true := by decide +kernel
lemma bound10 : 1 + B 10 ≤ (P011.M (T 10)).card :=
  le_trans (sound 7 33 20 _ 0 3 m10part0 (sound 7 36 3 _ 33 0 m10part20 (Nat.zero_le _))) (Finset.card_filter_le _ _)

lemma m11part20 : verify 8 52 8 3794252065763233007119651143 32 = true := by decide +kernel
lemma m11part0 : verify 8 32 20 85045903939962155044590254879845524348512819477226298241956167371759818 0 = true := by decide +kernel
lemma bound11 : 1 + B 11 ≤ (P011.M (T 11)).card :=
  le_trans (sound 8 32 20 _ 0 8 m11part0 (sound 8 52 8 _ 32 0 m11part20 (Nat.zero_le _))) (Finset.card_filter_le _ _)

lemma m12part20 : verify 9 55 13 11553920693248820129945204886646577614105882952 32 = true := by decide +kernel
lemma m12part0 : verify 9 32 20 306764502143216018983581452635275356586559351946055237715632635742564555 0 = true := by decide +kernel
lemma bound12 : 1 + B 12 ≤ (P011.M (T 12)).card :=
  le_trans (sound 9 32 20 _ 0 13 m12part0 (sound 9 55 13 _ 32 0 m12part20 (Nat.zero_le _))) (Finset.card_filter_le _ _)

lemma m13part20 : verify 10 84 19 20766503388946880368614127805170026679688492571404146916267589141255 33 = true := by decide +kernel
lemma m13part0 : verify 10 33 20 141992048127168229074032568945826367723844982805192945964262724113318092 0 = true := by decide +kernel
lemma bound13 : 1 + B 13 ≤ (P011.M (T 13)).card :=
  le_trans (sound 10 33 20 _ 0 19 m13part0 (sound 10 84 19 _ 33 0 m13part20 (Nat.zero_le _))) (Finset.card_filter_le _ _)

lemma m14part40 : verify 11 89 5 182136857605714118 79 = true := by decide +kernel
lemma m14part20 : verify 11 79 20 362854885152053417381178313258361434166428224727550450711482613248332551 33 = true := by decide +kernel
lemma m14part0 : verify 11 33 20 142436686340958429805387287652297428356820506101020042233395815101026509 0 = true := by decide +kernel
lemma bound14 : 1 + B 14 ≤ (P011.M (T 14)).card :=
  le_trans (sound 11 33 20 _ 0 25 m14part0 (sound 11 79 20 _ 33 5 m14part20 (sound 11 89 5 _ 79 0 m14part40 (Nat.zero_le _)))) (Finset.card_filter_le _ _)

lemma m15part40 : verify 12 136 12 1079219092266166597210695756881332560244935 81 = true := by decide +kernel
lemma m15part20 : verify 12 81 20 390468610551995791933633681261075251138272010016392281101753752804160197 40 = true := by decide +kernel
lemma m15part0 : verify 12 40 20 249851959185591788944072925865346767021739838602196744463343129533145294 0 = true := by decide +kernel
lemma bound15 : 1 + B 15 ≤ (P011.M (T 15)).card :=
  le_trans (sound 12 40 20 _ 0 32 m15part0 (sound 12 81 20 _ 40 12 m15part20 (sound 12 136 12 _ 81 0 m15part40 (Nat.zero_le _)))) (Finset.card_filter_le _ _)

lemma m16part40 : verify 13 146 19 61198247683964097281959263074378384175851335165779885266339066589699 88 = true := by decide +kernel
lemma m16part20 : verify 13 88 20 142396986976372035702463720715192007882554503657542202457028892934861573 45 = true := by decide +kernel
lemma m16part0 : verify 13 45 20 388742760763250362485533322864431779327375321039425991998706550783930575 0 = true := by decide +kernel
lemma bound16 : 1 + B 16 ≤ (P011.M (T 16)).card :=
  le_trans (sound 13 45 20 _ 0 39 m16part0 (sound 13 88 20 _ 45 19 m16part20 (sound 13 146 19 _ 88 0 m16part40 (Nat.zero_le _)))) (Finset.card_filter_le _ _)

lemma m17part60 : verify 14 202 7 4586248213125158096892614 148 = true := by decide +kernel
lemma m17part40 : verify 14 148 20 278254578962422157433799980746782356493903678520003854627098666026984003 91 = true := by decide +kernel
lemma m17part20 : verify 14 91 20 114783263244444294642083837112580589023228448535818368090534719778214220 54 = true := by decide +kernel
lemma m17part0 : verify 14 54 20 171324061862855712658372470546883904101548157239102196882343819226448080 0 = true := by decide +kernel
lemma bound17 : 1 + B 17 ≤ (P011.M (T 17)).card :=
  le_trans (sound 14 54 20 _ 0 47 m17part0 (sound 14 91 20 _ 54 27 m17part20 (sound 14 148 20 _ 91 7 m17part40 (sound 14 202 7 _ 148 0 m17part60 (Nat.zero_le _))))) (Finset.card_filter_le _ _)

lemma m18part60 : verify 15 239 15 265666761008723148353095849519917486816605600196113105 160 = true := by decide +kernel
lemma m18part40 : verify 15 160 20 418102141037544412517466550100524769899583002042369079570980376160007241 94 = true := by decide +kernel
lemma m18part20 : verify 15 94 20 227354398893044911704715621889415874720330350031974514539080130312040911 56 = true := by decide +kernel
lemma m18part0 : verify 15 56 20 115639330536124101315685458487203749066450945462437722490419879592661201 0 = true := by decide +kernel
lemma bound18 : 1 + B 18 ≤ (P011.M (T 18)).card :=
  le_trans (sound 15 56 20 _ 0 55 m18part0 (sound 15 94 20 _ 56 35 m18part20 (sound 15 160 20 _ 94 15 m18part40 (sound 15 239 15 _ 160 0 m18part60 (Nat.zero_le _))))) (Finset.card_filter_le _ _)

lemma m19part80 : verify 16 361 4 35393890731084 322 = true := by decide +kernel
lemma m19part60 : verify 16 322 20 339157199069357439104632902748530219882189062932472337516118794593153746 165 = true := by decide +kernel
lemma m19part40 : verify 16 165 20 445715968357481636501925370547354995839648512586476423531633347383034628 111 = true := by decide +kernel
lemma m19part20 : verify 16 111 20 389208239397131151319655129884299474715874675906767014736126793384010192 56 = true := by decide +kernel
lemma m19part0 : verify 16 56 20 116070795020807467452335836387263069827336777915887202089472774879912146 0 = true := by decide +kernel
lemma bound19 : 1 + B 19 ≤ (P011.M (T 19)).card :=
  le_trans (sound 16 56 20 _ 0 64 m19part0 (sound 16 111 20 _ 56 44 m19part20 (sound 16 165 20 _ 111 24 m19part40 (sound 16 322 20 _ 165 4 m19part60 (sound 16 361 4 _ 322 0 m19part80 (Nat.zero_le _)))))) (Finset.card_filter_le _ _)

lemma m20part80 : verify 17 406 13 24512445326907303881473781599408826488939667787 369 = true := by decide +kernel
lemma m20part60 : verify 17 369 20 283032581210912025283252203589934002186353870445271140800149421169631564 228 = true := by decide +kernel
lemma m20part40 : verify 17 228 20 255493862919571333365676100895397109174343192627756320615968915344626760 125 = true := by decide +kernel
lemma m20part20 : verify 17 125 20 472008655085572081997344036847708523779004205576057130371848786034373073 56 = true := by decide +kernel
lemma m20part0 : verify 17 56 20 116502259505490833588986214287322390588222610369336681688525670167163091 0 = true := by decide +kernel
lemma bound20 : 1 + B 20 ≤ (P011.M (T 20)).card :=
  le_trans (sound 17 56 20 _ 0 73 m20part0 (sound 17 125 20 _ 56 53 m20part20 (sound 17 228 20 _ 125 33 m20part40 (sound 17 369 20 _ 228 13 m20part60 (sound 17 406 13 _ 369 0 m20part80 (Nat.zero_le _)))))) (Finset.card_filter_le _ _)

lemma m21part100 : verify 18 605 3 18441114179 576 = true := by decide +kernel
lemma m21part80 : verify 18 576 20 86839388878863477571947547692802481422586961967579208335359098361016652 369 = true := by decide +kernel
lemma m21part60 : verify 18 369 20 283424265674337313967514056158039960147984040169376798369847703001694606 233 = true := by decide +kernel
lemma m21part40 : verify 18 233 20 556933426513196259360094368157435227589438381178144316533733500497207890 149 = true := by decide +kernel
lemma m21part20 : verify 18 149 20 500498690231180756778216908054886978689015769631765927744310869833892306 56 = true := by decide +kernel
lemma m21part0 : verify 18 56 20 116933723990174199725636592187381711349108442822786161287578565454414036 0 = true := by decide +kernel
lemma bound21 : 1 + B 21 ≤ (P011.M (T 21)).card :=
  le_trans (sound 18 56 20 _ 0 83 m21part0 (sound 18 149 20 _ 56 63 m21part20 (sound 18 233 20 _ 149 43 m21part40 (sound 18 369 20 _ 233 23 m21part60 (sound 18 576 20 _ 369 3 m21part80 (sound 18 605 3 _ 576 0 m21part100 (Nat.zero_le _))))))) (Finset.card_filter_le _ _)

lemma m22part100 : verify 19 856 13 30291458405029960621077251130856635406368150277 615 = true := by decide +kernel
lemma m22part80 : verify 19 615 20 283444781901882509469183167594945464648783765190440634898363359002920198 390 = true := by decide +kernel
lemma m22part60 : verify 19 390 20 501267567378959028551481926220817852947504584090661436482867074576986771 238 = true := by decide +kernel
lemma m22part40 : verify 19 238 20 116091330924505944520737641696514624401497012307922451567573523830695178 177 = true := by decide +kernel
lemma m22part20 : verify 19 177 20 443990641996300916052918470476584001988759182911342603801589629950710227 56 = true := by decide +kernel
lemma m22part0 : verify 19 56 20 117365188474857565862286970087441032109994275276235640886631460741664981 0 = true := by decide +kernel
lemma bound22 : 1 + B 22 ≤ (P011.M (T 22)).card :=
  le_trans (sound 19 56 20 _ 0 93 m22part0 (sound 19 177 20 _ 56 73 m22part20 (sound 19 238 20 _ 177 53 m22part40 (sound 19 390 20 _ 238 33 m22part60 (sound 19 615 20 _ 390 13 m22part80 (sound 19 856 13 _ 615 0 m22part100 (Nat.zero_le _))))))) (Finset.card_filter_le _ _)

lemma m23part120 : verify 20 988 4 40690773713553 979 = true := by decide +kernel
lemma m23part100 : verify 20 979 20 529791929423167678795419953189616729225785926088400690822598900476593355 615 = true := by decide +kernel
lemma m23part80 : verify 20 615 20 283876246382165826416505858374616947047295136691193366779680889296421955 408 = true := by decide +kernel
lemma m23part60 : verify 20 408 20 388796899585930323534682902161501404927652219934726882901431876852417542 288 = true := by decide +kernel
lemma m23part40 : verify 20 288 20 612213970907937060671563225448619432659450811021048608833669343354847827 225 = true := by decide +kernel
lemma m23part20 : verify 20 225 20 387934395208186240835526756519602378782655128271160167826250880338190804 56 = true := by decide +kernel
lemma m23part0 : verify 20 56 20 117796652959540931998937347987500352870880107729685120485684356028915926 0 = true := by decide +kernel
lemma bound23 : 1 + B 23 ≤ (P011.M (T 23)).card :=
  le_trans (sound 20 56 20 _ 0 104 m23part0 (sound 20 225 20 _ 56 84 m23part20 (sound 20 288 20 _ 225 64 m23part40 (sound 20 408 20 _ 288 44 m23part60 (sound 20 615 20 _ 408 24 m23part80 (sound 20 979 20 _ 615 4 m23part100 (sound 20 988 4 _ 979 0 m23part120 (Nat.zero_le _)))))))) (Finset.card_filter_le _ _)

lemma m24part120 : verify 21 1592 15 270162625629623190098210033947545234165854241753162825 1008 = true := by decide +kernel
lemma m24part100 : verify 21 1008 20 445264506235482020247984215106661716765376178436542567503553651099337930 646 = true := by decide +kernel
lemma m24part80 : verify 21 646 20 582450290574581900612960579666771368530015229188552144761691300854854987 440 = true := by decide +kernel
lemma m24part60 : verify 21 440 20 388352266053477369441312758789995914984514326294042854923109298055980360 324 = true := by decide +kernel
lemma m24part40 : verify 21 324 20 528112307494582128478160484667604150924363201437857601438009909212418514 231 = true := by decide +kernel
lemma m24part20 : verify 21 231 20 144999444709468461460307742845981224557008362205110067426630544835047893 56 = true := by decide +kernel
lemma m24part0 : verify 21 56 20 118228117444224298135587725887559673631765940183134600084737251316166871 0 = true := by decide +kernel
lemma bound24 : 1 + B 24 ≤ (P011.M (T 24)).card :=
  le_trans (sound 21 56 20 _ 0 115 m24part0 (sound 21 231 20 _ 56 95 m24part20 (sound 21 324 20 _ 231 75 m24part40 (sound 21 440 20 _ 324 55 m24part60 (sound 21 646 20 _ 440 35 m24part80 (sound 21 1008 20 _ 646 15 m24part100 (sound 21 1592 15 _ 1008 0 m24part120 (Nat.zero_le _)))))))) (Finset.card_filter_le _ _)

lemma m25part140 : verify 22 1605 7 3953079794167555079074515 1584 = true := by decide +kernel
lemma m25part120 : verify 22 1584 20 585444211600927756269071597097073484005740656350101693171126650615395205 1008 = true := by decide +kernel
lemma m25part100 : verify 22 1008 20 116178432540194696010287917600306166650743423856168842321568311507710982 666 = true := by decide +kernel
lemma m25part80 : verify 22 666 20 500511964598355726010819219822655354112545675935522165975561197245519309 521 = true := by decide +kernel
lemma m25part60 : verify 22 521 20 369406278846189405463486040635774189815834774320031642851701759507522954 385 = true := by decide +kernel
lemma m25part40 : verify 22 385 20 611344187205322651797686259870993199058058048436736345196685713378714067 231 = true := by decide +kernel
lemma m25part20 : verify 22 231 20 145430909194151827596958120746040545317894194658559547025683440122298838 56 = true := by decide +kernel
lemma m25part0 : verify 22 56 20 118659581928907664272238103787618994392651772636584079683790146603417816 0 = true := by decide +kernel
lemma bound25 : 1 + B 25 ≤ (P011.M (T 25)).card :=
  le_trans (sound 22 56 20 _ 0 127 m25part0 (sound 22 231 20 _ 56 107 m25part20 (sound 22 385 20 _ 231 87 m25part40 (sound 22 521 20 _ 385 67 m25part60 (sound 22 666 20 _ 521 47 m25part80 (sound 22 1008 20 _ 666 27 m25part100 (sound 22 1584 20 _ 1008 7 m25part120 (sound 22 1605 7 _ 1584 0 m25part140 (Nat.zero_le _))))))))) (Finset.card_filter_le _ _)

lemma m26part140 : verify 23 2587 19 76154366012294630383486419421756782215686303642492707431786814424006 1633 = true := by decide +kernel
lemma m26part120 : verify 23 1633 20 528961743018046326980292564675877030229724097104138365788204869205411407 1398 = true := by decide +kernel
lemma m26part100 : verify 23 1398 20 669141807290253671344129596387166285715048129740865127030995422838079823 966 = true := by decide +kernel
lemma m26part80 : verify 23 966 20 340943739769384121209353045846637583184476900475654472619643924801205773 609 = true := by decide +kernel
lemma m26part60 : verify 23 609 20 201076137119568201642104309776801985618076425389005720229799233072162316 465 = true := by decide +kernel
lemma m26part40 : verify 23 465 20 555281104530374789281491885162323865072348599616517330020385789356618196 231 = true := by decide +kernel
lemma m26part20 : verify 23 231 20 145862373678835193733608498646099866078780027112009026624736335409549783 56 = true := by decide +kernel
lemma m26part0 : verify 23 56 20 119091046413591030408888481687678315153537605090033559282843041890668761 0 = true := by decide +kernel
lemma bound26 : 1 + B 26 ≤ (P011.M (T 26)).card :=
  le_trans (sound 23 56 20 _ 0 139 m26part0 (sound 23 231 20 _ 56 119 m26part20 (sound 23 465 20 _ 231 99 m26part40 (sound 23 609 20 _ 465 79 m26part60 (sound 23 966 20 _ 609 59 m26part80 (sound 23 1398 20 _ 966 39 m26part100 (sound 23 1633 20 _ 1398 19 m26part120 (sound 23 2587 19 _ 1633 0 m26part140 (Nat.zero_le _))))))))) (Finset.card_filter_le _ _)

lemma m27part160 : verify 24 2616 12 7335136527552485653306417381620365556003280 2576 = true := by decide +kernel
lemma m27part140 : verify 24 2576 20 340498884424786114227286242999796689264323850101704667154724589895185667 1647 = true := by decide +kernel
lemma m27part120 : verify 24 1647 20 584661010721649407583444226690299261390559256129301590417799083085321866 1097 = true := by decide +kernel
lemma m27part100 : verify 24 1097 20 415979695240675713720135640951910336628245401640933726063941139247469140 987 = true := by decide +kernel
lemma m27part80 : verify 24 987 20 723869740644664999930318503556691182832400163284872219446798629304304709 746 = true := by decide +kernel
lemma m27part60 : verify 24 746 20 498376033938259731862180140947916089001866038143182768756347332300936650 597 = true := by decide +kernel
lemma m27part40 : verify 24 597 20 313706296786394882293058303356015194993248308537975082546315329189528021 231 = true := by decide +kernel
lemma m27part20 : verify 24 231 20 146293838163518559870258876546159186839665859565458506223789230696800728 56 = true := by decide +kernel
lemma m27part0 : verify 24 56 20 119522510898274396545538859587737635914423437543483038881895937177919706 0 = true := by decide +kernel
lemma bound27 : 1 + B 27 ≤ (P011.M (T 27)).card :=
  le_trans (sound 24 56 20 _ 0 152 m27part0 (sound 24 231 20 _ 56 132 m27part20 (sound 24 597 20 _ 231 112 m27part40 (sound 24 746 20 _ 597 92 m27part60 (sound 24 987 20 _ 746 72 m27part80 (sound 24 1097 20 _ 987 52 m27part100 (sound 24 1647 20 _ 1097 32 m27part120 (sound 24 2576 20 _ 1647 12 m27part140 (sound 24 2616 12 _ 2576 0 m27part160 (Nat.zero_le _)))))))))) (Finset.card_filter_le _ _)

lemma m28part180 : verify 25 4215 5 258755308575815053 4194 = true := by decide +kernel
lemma m28part160 : verify 25 4194 20 172195404526477773721962644896143533423912252858977907190198819840955268 2660 = true := by decide +kernel
lemma m28part140 : verify 25 2660 20 640676839317617930761328772088515263667936251217451158900008867241493315 2440 = true := by decide +kernel
lemma m28part120 : verify 25 2440 20 88612332906018399963860534759252755574298103642988319337252878223479445 1598 = true := by decide +kernel
lemma m28part100 : verify 25 1598 20 229146397961009300786307271979209248252092947324415155611675731660396044 1076 = true := by decide +kernel
lemma m28part80 : verify 25 1076 20 751517893138741023729435888055209116520699240330295245395093537993373063 841 = true := by decide +kernel
lemma m28part60 : verify 25 841 20 611398658113714312466401432325056001725721926701492489303515639373189588 608 = true := by decide +kernel
lemma m28part40 : verify 25 608 20 257988383984802587260602982697270833141658221588050839034613409590628822 231 = true := by decide +kernel
lemma m28part20 : verify 25 231 20 146725302648201926006909254446218507600551692018907985822842125984051673 56 = true := by decide +kernel
lemma m28part0 : verify 25 56 20 119953975382957762682189237487796956675309269996932518480948832465170651 0 = true := by decide +kernel
lemma bound28 : 1 + B 28 ≤ (P011.M (T 28)).card :=
  le_trans (sound 25 56 20 _ 0 165 m28part0 (sound 25 231 20 _ 56 145 m28part20 (sound 25 608 20 _ 231 125 m28part40 (sound 25 841 20 _ 608 105 m28part60 (sound 25 1076 20 _ 841 85 m28part80 (sound 25 1598 20 _ 1076 65 m28part100 (sound 25 2440 20 _ 1598 45 m28part120 (sound 25 2660 20 _ 2440 25 m28part140 (sound 25 4194 20 _ 2660 5 m28part160 (sound 25 4215 5 _ 4194 0 m28part180 (Nat.zero_le _))))))))))) (Finset.card_filter_le _ _)

lemma m29part180 : verify 26 4237 19 135892484608384705828940904035460285525972253570065554199225514161743 4092 = true := by decide +kernel
lemma m29part160 : verify 26 4092 20 424976700519952065246064899685322583516345177569468886775762174708577603 2665 = true := by decide +kernel
lemma m29part140 : verify 26 2665 20 640319927573784604136280802270924617061362504770166853987617920853853838 1796 = true := by decide +kernel
lemma m29part120 : verify 26 1796 20 777848842300941780128765126540577166125387239596509761156795182205382928 1610 = true := by decide +kernel
lemma m29part100 : verify 26 1610 20 341678796731413619824372927627905623086078808530692572519223536269420040 1221 = true := by decide +kernel
lemma m29part80 : verify 26 1221 20 611426142871444681050145164487284293811348388513878308471299679214151177 989 = true := by decide +kernel
lemma m29part60 : verify 26 989 20 554790853086969383495820553802369923588879908973735817581905948946031061 608 = true := by decide +kernel
lemma m29part40 : verify 26 608 20 258419848469485953397253360597330153902544054041500318633666304877879767 231 = true := by decide +kernel
lemma m29part20 : verify 26 231 20 147156767132885292143559632346277828361437524472357465421895021271302618 56 = true := by decide +kernel
lemma m29part0 : verify 26 56 20 120385439867641128818839615387856277436195102450381998080001727752421596 0 = true := by decide +kernel
lemma bound29 : 1 + B 29 ≤ (P011.M (T 29)).card :=
  le_trans (sound 26 56 20 _ 0 179 m29part0 (sound 26 231 20 _ 56 159 m29part20 (sound 26 608 20 _ 231 139 m29part40 (sound 26 989 20 _ 608 119 m29part60 (sound 26 1221 20 _ 989 99 m29part80 (sound 26 1610 20 _ 1221 79 m29part100 (sound 26 1796 20 _ 1610 59 m29part120 (sound 26 2665 20 _ 1796 39 m29part140 (sound 26 4092 20 _ 2665 19 m29part160 (sound 26 4237 19 _ 4092 0 m29part180 (Nat.zero_le _))))))))))) (Finset.card_filter_le _ _)

lemma m30part200 : verify 27 6964 13 20072142845811217253021805645932337685841633680 6773 = true := by decide +kernel
lemma m30part180 : verify 27 6773 20 368867904565830200380100470283511973460056148652922694282196695933273678 4283 = true := by decide +kernel
lemma m30part160 : verify 27 4283 20 472063221381415208137383638134634136999666483599450556944178552137130840 4147 = true := by decide +kernel
lemma m30part140 : verify 27 4147 20 145040534317679819542097165943790816792063439521994111242161881749184784 2605 = true := by decide +kernel
lemma m30part120 : verify 27 2605 20 369717142936463996944891450851262750326715085303919128502397548409161097 1828 = true := by decide +kernel
lemma m30part100 : verify 27 1828 20 555322169643343875196793511852561045595459827294449478327017788455315149 1385 = true := by decide +kernel
lemma m30part80 : verify 27 1385 20 750303255546988362564048855965670405040627197754310217256705402464130699 1186 = true := by decide +kernel
lemma m30part60 : verify 27 1186 20 498409925182883092638952841877098723357520069296388652948202322904838614 608 = true := by decide +kernel
lemma m30part40 : verify 27 608 20 258851312954169319533903738497389474663429886494949798232719200165130712 231 = true := by decide +kernel
lemma m30part20 : verify 27 231 20 147588231617568658280210010246337149122323356925806945020947916558553563 56 = true := by decide +kernel
lemma m30part0 : verify 27 56 20 120816904352324494955489993287915598197080934903831477679054623039672541 0 = true := by decide +kernel
lemma bound30 : 1 + B 30 ≤ (P011.M (T 30)).card :=
  le_trans (sound 27 56 20 _ 0 193 m30part0 (sound 27 231 20 _ 56 173 m30part20 (sound 27 608 20 _ 231 153 m30part40 (sound 27 1186 20 _ 608 133 m30part60 (sound 27 1385 20 _ 1186 113 m30part80 (sound 27 1828 20 _ 1385 93 m30part100 (sound 27 2605 20 _ 1828 73 m30part120 (sound 27 4147 20 _ 2605 53 m30part140 (sound 27 4283 20 _ 4147 33 m30part160 (sound 27 6773 20 _ 4283 13 m30part180 (sound 27 6964 13 _ 6773 0 m30part200 (Nat.zero_le _)))))))))))) (Finset.card_filter_le _ _)

lemma m31part220 : verify 28 6888 8 37336797365014158039357896010 6853 = true := by decide +kernel
lemma m31part200 : verify 28 6853 20 556204695053757166649552519791986330522644466559698907827224250403324955 6477 = true := by decide +kernel
lemma m31part180 : verify 28 6477 20 387813617032078502708113770002477291910638975027586953072575244885853383 4317 = true := by decide +kernel
lemma m31part160 : verify 28 4317 20 608817672667657765830742649151882220676666853108041930119280066265945937 3571 = true := by decide +kernel
lemma m31part140 : verify 28 3571 20 482449874973561717381658285800509640501440495409051101751250519732016971 2762 = true := by decide +kernel
lemma m31part120 : verify 28 2762 20 751531708457912073926926133144943163039694301991836059363014234784417547 1987 = true := by decide +kernel
lemma m31part100 : verify 28 1987 20 723099923870341931465816756123249065306455875107774546733522081797174172 1652 = true := by decide +kernel
lemma m31part80 : verify 28 1652 20 778793274493897764704645679989584499346305981042351532920811248031381325 1453 = true := by decide +kernel
lemma m31part60 : verify 28 1453 20 806745885563093825125533699020680429861264421235094784496599343921463767 608 = true := by decide +kernel
lemma m31part40 : verify 28 608 20 259282777438852685670554116397448795424315718948399277831772095452381657 231 = true := by decide +kernel
lemma m31part20 : verify 28 231 20 148019696102252024416860388146396469883209189379256424620000811845804508 56 = true := by decide +kernel
lemma m31part0 : verify 28 56 20 121248368837007861092140371187974918957966767357280957278107518326923486 0 = true := by decide +kernel
lemma bound31 : 1 + B 31 ≤ (P011.M (T 31)).card :=
  le_trans (sound 28 56 20 _ 0 208 m31part0 (sound 28 231 20 _ 56 188 m31part20 (sound 28 608 20 _ 231 168 m31part40 (sound 28 1453 20 _ 608 148 m31part60 (sound 28 1652 20 _ 1453 128 m31part80 (sound 28 1987 20 _ 1652 108 m31part100 (sound 28 2762 20 _ 1987 88 m31part120 (sound 28 3571 20 _ 2762 68 m31part140 (sound 28 4317 20 _ 3571 48 m31part160 (sound 28 6477 20 _ 4317 28 m31part180 (sound 28 6853 20 _ 6477 8 m31part200 (sound 28 6888 8 _ 6853 0 m31part220 (Nat.zero_le _))))))))))))) (Finset.card_filter_le _ _)

lemma m32part240 : verify 29 16724 3 3447539604 15127 = true := by decide +kernel
lemma m32part220 : verify 29 15127 20 565709226895491522850581831056746893397377497504560098928362708098716179 10948 = true := by decide +kernel
lemma m32part200 : verify 29 10948 20 341274722905437463769272260608486138084707580262111932100994765600868047 6930 = true := by decide +kernel
lemma m32part180 : verify 29 6930 20 499683793700518768405620017768268583132146415146412192929331077105660826 6710 = true := by decide +kernel
lemma m32part160 : verify 29 6710 20 145478845721115386716270762953374372578270755087307816883769313352800139 4325 = true := by decide +kernel
lemma m32part140 : verify 29 4325 20 779494752030076738939953959309601934145557269371505612276908222266754765 2969 = true := by decide +kernel
lemma m32part120 : verify 29 2969 20 554897557141256698188358613743495821245213970399504978672658882494288666 2563 = true := by decide +kernel
lemma m32part100 : verify 29 2563 20 146328110663273008792944040729350354341405002240685254141007798664709835 1977 = true := by decide +kernel
lemma m32part80 : verify 29 1977 20 610111330634999032855340373509235274282403247167791814411774333480682332 1508 = true := by decide +kernel
lemma m32part60 : verify 29 1508 20 90689807421581788079113483968106045839569503515106009837842693225550296 608 = true := by decide +kernel
lemma m32part40 : verify 29 608 20 259714241923536051807204494297508116185201551401848757430824990739632602 231 = true := by decide +kernel
lemma m32part20 : verify 29 231 20 148451160586935390553510766046455790644095021832705904219053707133055453 56 = true := by decide +kernel
lemma m32part0 : verify 29 56 20 121679833321691227228790749088034239718852599810730436877160413614174431 0 = true := by decide +kernel
lemma bound32 : 1 + B 32 ≤ (P011.M (T 32)).card :=
  le_trans (sound 29 56 20 _ 0 223 m32part0 (sound 29 231 20 _ 56 203 m32part20 (sound 29 608 20 _ 231 183 m32part40 (sound 29 1508 20 _ 608 163 m32part60 (sound 29 1977 20 _ 1508 143 m32part80 (sound 29 2563 20 _ 1977 123 m32part100 (sound 29 2969 20 _ 2563 103 m32part120 (sound 29 4325 20 _ 2969 83 m32part140 (sound 29 6710 20 _ 4325 63 m32part160 (sound 29 6930 20 _ 6710 43 m32part180 (sound 29 10948 20 _ 6930 23 m32part200 (sound 29 15127 20 _ 10948 3 m32part220 (sound 29 16724 3 _ 15127 0 m32part240 (Nat.zero_le _)))))))))))))) (Finset.card_filter_le _ _)

lemma m33part240 : verify 30 11700 19 204125618121588960229222195341853641266288088298967958852337963906247 11069 = true := by decide +kernel
lemma m33part220 : verify 30 11069 20 860313724847994956757790075600750815477492048277452469119341414559332307 9349 = true := by decide +kernel
lemma m33part200 : verify 30 9349 20 538540233716467305647082591657758057491487364570077883785913691287598798 6964 = true := by decide +kernel
lemma m33part180 : verify 30 6964 20 860683350967766568939146964026797836219226228004692735447839113519899808 4791 = true := by decide +kernel
lemma m33part160 : verify 30 4791 20 835328386328052586719956346253010633140906275570465453101733146697151685 4503 = true := by decide +kernel
lemma m33part140 : verify 30 4503 20 861189923166086619605241035082239482897427456165386720091449880698292238 3338 = true := by decide +kernel
lemma m33part120 : verify 30 3338 20 834808479495820604965905910900435962635111748733274782437385484165723982 3105 = true := by decide +kernel
lemma m33part100 : verify 30 3105 20 861545904660041112535718298183632893158248034179844359376731319854474955 2576 = true := by decide +kernel
lemma m33part80 : verify 30 2576 20 343072635927514609803798882573133939834697289394055523389014777804444509 1508 = true := by decide +kernel
lemma m33part60 : verify 30 1508 20 91121271906265154215763861868165366600455335968555489436895588512801241 608 = true := by decide +kernel
lemma m33part40 : verify 30 608 20 260145706408219417943854872197567436946087383855298237029877886026883547 231 = true := by decide +kernel
lemma m33part20 : verify 30 231 20 148882625071618756690161143946515111404980854286155383818106602420306398 56 = true := by decide +kernel
lemma m33part0 : verify 30 56 20 122111297806374593365441126988093560479738432264179916476213308901425376 0 = true := by decide +kernel
lemma bound33 : 1 + B 33 ≤ (P011.M (T 33)).card :=
  le_trans (sound 30 56 20 _ 0 239 m33part0 (sound 30 231 20 _ 56 219 m33part20 (sound 30 608 20 _ 231 199 m33part40 (sound 30 1508 20 _ 608 179 m33part60 (sound 30 2576 20 _ 1508 159 m33part80 (sound 30 3105 20 _ 2576 139 m33part100 (sound 30 3338 20 _ 3105 119 m33part120 (sound 30 4503 20 _ 3338 99 m33part140 (sound 30 4791 20 _ 4503 79 m33part160 (sound 30 6964 20 _ 4791 59 m33part180 (sound 30 9349 20 _ 6964 39 m33part200 (sound 30 11069 20 _ 9349 19 m33part220 (sound 30 11700 19 _ 11069 0 m33part240 (Nat.zero_le _)))))))))))))) (Finset.card_filter_le _ _)

lemma m34part260 : verify 31 28652 15 223080149254025072883989924493753013167452624630133983 18232 = true := by decide +kernel
lemma m34part240 : verify 31 18232 20 443465895894675840120656324443931340305359291950310872668262812049040087 17710 = true := by decide +kernel
lemma m34part220 : verify 31 17710 20 341699339312742083849101907878412537393148174721232527780396924784141640 11181 = true := by decide +kernel
lemma m34part200 : verify 31 11181 20 695507024284220329216389884082398872129337269169083484655694770123153876 10912 = true := by decide +kernel
lemma m34part180 : verify 31 10912 20 426218461220255924946823333763175403214335587933982438201715203604260622 7087 = true := by decide +kernel
lemma m34part160 : verify 31 7087 20 888803733796980473443020141573876798565282721841692283615623711452628164 4825 = true := by decide +kernel
lemma m34part140 : verify 31 4825 20 806783820621347425493167793555924201372647785514598808284944431156140049 4180 = true := by decide +kernel
lemma m34part120 : verify 31 4180 20 258892378067137110514213447736191830297976614314821834198500550085494670 3427 = true := by decide +kernel
lemma m34part100 : verify 31 3427 20 889673009071555315663100511756644493684833717067070965313857146081338075 2585 = true := by decide +kernel
lemma m34part80 : verify 31 2585 20 231271812431266224283555638234276556354464109800954024435278638774313822 1508 = true := by decide +kernel
lemma m34part60 : verify 31 1508 20 91552736390948520352414239768224687361341168422004969035948483800052186 608 = true := by decide +kernel
lemma m34part40 : verify 31 608 20 260577170892902784080505250097626757706973216308747716628930781314134492 231 = true := by decide +kernel
lemma m34part20 : verify 31 231 20 149314089556302122826811521846574432165866686739604863417159497707557343 56 = true := by decide +kernel
lemma m34part0 : verify 31 56 20 122542762291057959502091504888152881240624264717629396075266204188676321 0 = true := by decide +kernel
lemma bound34 : 1 + B 34 ≤ (P011.M (T 34)).card :=
  le_trans (sound 31 56 20 _ 0 255 m34part0 (sound 31 231 20 _ 56 235 m34part20 (sound 31 608 20 _ 231 215 m34part40 (sound 31 1508 20 _ 608 195 m34part60 (sound 31 2585 20 _ 1508 175 m34part80 (sound 31 3427 20 _ 2585 155 m34part100 (sound 31 4180 20 _ 3427 135 m34part120 (sound 31 4825 20 _ 4180 115 m34part140 (sound 31 7087 20 _ 4825 95 m34part160 (sound 31 10912 20 _ 7087 75 m34part180 (sound 31 11181 20 _ 10912 55 m34part200 (sound 31 17710 20 _ 11181 35 m34part220 (sound 31 18232 20 _ 17710 15 m34part240 (sound 31 28652 15 _ 18232 0 m34part260 (Nat.zero_le _))))))))))))))) (Finset.card_filter_le _ _)

lemma m35part280 : verify 32 28191 12 10907027154920789576107939185572196487075980 17999 = true := by decide +kernel
lemma m35part260 : verify 32 17999 20 527311229468919511838145701529713881102920533916484139277157870644618373 17766 = true := by decide +kernel
lemma m35part240 : verify 32 17766 20 173941798363310270943094478455848436437616793251828866843568313160770720 11467 = true := by decide +kernel
lemma m35part220 : verify 32 11467 20 944449089744238854315213628998332248559386914717215959819661442536503372 11234 = true := by decide +kernel
lemma m35part200 : verify 32 11234 20 526718425111717193396657008003595713227166266752871916145278366945457378 7752 = true := by decide +kernel
lemma m35part180 : verify 32 7752 20 890987303180991252294179884201434467506902815047266556503726632214509390 7341 = true := by decide +kernel
lemma m35part160 : verify 32 7341 20 636390122287998620242658826234477799539069044271666717814131433897326674 5778 = true := by decide +kernel
lemma m35part140 : verify 32 5778 20 511822740262481280973827660604290408615139993953354984081847549014595405 5147 = true := by decide +kernel
lemma m35part120 : verify 32 5147 20 861134959334368188229145921760744909579253627502162933165989670939566746 4181 = true := by decide +kernel
lemma m35part100 : verify 32 4181 20 721846903953644073913134802716765118971933272455685376453773293138834140 2585 = true := by decide +kernel
lemma m35part80 : verify 32 2585 20 231703276915949590420206016134335877115349942254403504034331534061564767 1508 = true := by decide +kernel
lemma m35part60 : verify 32 1508 20 91984200875631886489064617668284008122227000875454448635001379087303131 608 = true := by decide +kernel
lemma m35part40 : verify 32 608 20 261008635377586150217155627997686078467859048762197196227983676601385437 231 = true := by decide +kernel
lemma m35part20 : verify 32 231 20 149745554040985488963461899746633752926752519193054343016212392994808288 56 = true := by decide +kernel
lemma m35part0 : verify 32 56 20 122974226775741325638741882788212202001510097171078875674319099475927266 0 = true := by decide +kernel
lemma bound35 : 1 + B 35 ≤ (P011.M (T 35)).card :=
  le_trans (sound 32 56 20 _ 0 272 m35part0 (sound 32 231 20 _ 56 252 m35part20 (sound 32 608 20 _ 231 232 m35part40 (sound 32 1508 20 _ 608 212 m35part60 (sound 32 2585 20 _ 1508 192 m35part80 (sound 32 4181 20 _ 2585 172 m35part100 (sound 32 5147 20 _ 4181 152 m35part120 (sound 32 5778 20 _ 5147 132 m35part140 (sound 32 7341 20 _ 5778 112 m35part160 (sound 32 7752 20 _ 7341 92 m35part180 (sound 32 11234 20 _ 7752 72 m35part200 (sound 32 11467 20 _ 11234 52 m35part220 (sound 32 17766 20 _ 11467 32 m35part240 (sound 32 17999 20 _ 17766 12 m35part260 (sound 32 28191 12 _ 17999 0 m35part280 (Nat.zero_le _)))))))))))))))) (Finset.card_filter_le _ _)

lemma m36part300 : verify 33 46423 9 88508152566749018801158837871189 46347 = true := by decide +kernel
lemma m36part280 : verify 33 46347 20 453839033538962467677672654019735007520168536345998656484355403043637322 28895 = true := by decide +kernel
lemma m36part260 : verify 33 28895 20 751583747776649654386714834213816507629990256706200720574165052017713750 28644 = true := by decide +kernel
lemma m36part240 : verify 33 28644 20 426232151813850762864158566812416576602056393273897427327893408821597706 18088 = true := by decide +kernel
lemma m36part220 : verify 33 18088 20 695096126782653806813315467302911022222349188933596326444543155290366291 17334 = true := by decide +kernel
lemma m36part200 : verify 33 17334 20 510844130760502551937299007680542215690250346107322474980995573255026575 11467 = true := by decide +kernel
lemma m36part180 : verify 33 11467 20 944462649029729936836165422824080559237476815822952974750700375057708259 8129 = true := by decide +kernel
lemma m36part160 : verify 33 8129 20 918498895657506915638642814029617675110107125889062973229202744849032029 6768 = true := by decide +kernel
lemma m36part140 : verify 33 6768 20 231285542316420466035859669916528967288013394215063443335906496604681993 5776 = true := by decide +kernel
lemma m36part120 : verify 33 5776 20 777943949201493742600996470532377193380655674961076577791885349997525136 4414 = true := by decide +kernel
lemma m36part100 : verify 33 4414 20 455975813376304885003692591333722144423142458930250856470285041041769181 2585 = true := by decide +kernel
lemma m36part80 : verify 33 2585 20 232134741400632956556856394034395197876235774707852983633384429348815712 1508 = true := by decide +kernel
lemma m36part60 : verify 33 1508 20 92415665360315252625714995568343328883112833328903928234054274374554076 608 = true := by decide +kernel
lemma m36part40 : verify 33 608 20 261440099862269516353806005897745399228744881215646675827036571888636382 231 = true := by decide +kernel
lemma m36part20 : verify 33 231 20 150177018525668855100112277646693073687638351646503822615265288282059233 56 = true := by decide +kernel
lemma m36part0 : verify 33 56 20 123405691260424691775392260688271522762395929624528355273371994763178211 0 = true := by decide +kernel
lemma bound36 : 1 + B 36 ≤ (P011.M (T 36)).card :=
  le_trans (sound 33 56 20 _ 0 289 m36part0 (sound 33 231 20 _ 56 269 m36part20 (sound 33 608 20 _ 231 249 m36part40 (sound 33 1508 20 _ 608 229 m36part60 (sound 33 2585 20 _ 1508 209 m36part80 (sound 33 4414 20 _ 2585 189 m36part100 (sound 33 5776 20 _ 4414 169 m36part120 (sound 33 6768 20 _ 5776 149 m36part140 (sound 33 8129 20 _ 6768 129 m36part160 (sound 33 11467 20 _ 8129 109 m36part180 (sound 33 17334 20 _ 11467 89 m36part200 (sound 33 18088 20 _ 17334 69 m36part220 (sound 33 28644 20 _ 18088 49 m36part240 (sound 33 28895 20 _ 28644 29 m36part260 (sound 33 46347 20 _ 28895 9 m36part280 (sound 33 46423 9 _ 46347 0 m36part300 (Nat.zero_le _))))))))))))))))) (Finset.card_filter_le _ _)

lemma m37part320 : verify 34 46365 7 4359434007173768466999380 45381 = true := by decide +kernel
lemma m37part300 : verify 34 45381 20 566482720669538066012911071534959390061735819449279567368061419981416076 29034 = true := by decide +kernel
lemma m37part280 : verify 34 29034 20 831398778517614954893868157297453052743358327323067377976260144596624089 28655 = true := by decide +kernel
lemma m37part260 : verify 34 28655 20 370600614487161147820820080664229565018839906926022884606989466672363140 18329 = true := by decide +kernel
lemma m37part240 : verify 34 18329 20 638628316194040456092475321152251953194903769346192721015787764668769376 17766 = true := by decide +kernel
lemma m37part220 : verify 34 17766 20 174804727332677003216395234255967077959256622492438909327904196801918212 12022 = true := by decide +kernel
lemma m37part200 : verify 34 12022 20 890555843707882949376601945862917880499031021623400410868003874400957955 11844 = true := by decide +kernel
lemma m37part180 : verify 34 11844 20 582140917515384387738747953692916003262054134471457161233672965773939809 10336 = true := by decide +kernel
lemma m37part160 : verify 34 10336 20 974572222989969711959166247598561414753980787627573942374857444123002827 8354 = true := by decide +kernel
lemma m37part140 : verify 34 8354 20 665756240930679435562743943821407790933148119298723633302449463043842910 6770 = true := by decide +kernel
lemma m37part120 : verify 34 6770 20 833589272403574982619921152148149175557206005899260775533722754848986276 4414 = true := by decide +kernel
lemma m37part100 : verify 34 4414 20 456407277860988251140342969233781465184028291383700336069337936329020126 2585 = true := by decide +kernel
lemma m37part80 : verify 34 2585 20 232566205885316322693506771934454518637121607161302463232437324636066657 1508 = true := by decide +kernel
lemma m37part60 : verify 34 1508 20 92847129844998618762365373468402649643998665782353407833107169661805021 608 = true := by decide +kernel
lemma m37part40 : verify 34 608 20 261871564346952882490456383797804719989630713669096155426089467175887327 231 = true := by decide +kernel
lemma m37part20 : verify 34 231 20 150608483010352221236762655546752394448524184099953302214318183569310178 56 = true := by decide +kernel
lemma m37part0 : verify 34 56 20 123837155745108057912042638588330843523281762077977834872424890050429156 0 = true := by decide +kernel
lemma bound37 : 1 + B 37 ≤ (P011.M (T 37)).card :=
  le_trans (sound 34 56 20 _ 0 307 m37part0 (sound 34 231 20 _ 56 287 m37part20 (sound 34 608 20 _ 231 267 m37part40 (sound 34 1508 20 _ 608 247 m37part60 (sound 34 2585 20 _ 1508 227 m37part80 (sound 34 4414 20 _ 2585 207 m37part100 (sound 34 6770 20 _ 4414 187 m37part120 (sound 34 8354 20 _ 6770 167 m37part140 (sound 34 10336 20 _ 8354 147 m37part160 (sound 34 11844 20 _ 10336 127 m37part180 (sound 34 12022 20 _ 11844 107 m37part200 (sound 34 17766 20 _ 12022 87 m37part220 (sound 34 18329 20 _ 17766 67 m37part240 (sound 34 28655 20 _ 18329 47 m37part260 (sound 34 29034 20 _ 28655 27 m37part280 (sound 34 45381 20 _ 29034 7 m37part300 (sound 34 46365 7 _ 45381 0 m37part320 (Nat.zero_le _)))))))))))))))))) (Finset.card_filter_le _ _)

lemma m38part340 : verify 35 75260 5 490440191994549771 75253 = true := by decide +kernel
lemma m38part320 : verify 35 75253 20 779615255368257954026772987404658880588806486585138432716191421073740114 73661 = true := by decide +kernel
lemma m38part300 : verify 35 73661 20 947841191988113807357703444706053466341740519538403905518636460386686539 46742 = true := by decide +kernel
lemma m38part280 : verify 35 46742 20 779264881354626146389502044550334161030290871814298686992738247511455892 45381 = true := by decide +kernel
lemma m38part260 : verify 35 45381 20 566920819828992105208877608372922591852765524074680708741818709439469065 29254 = true := by decide +kernel
lemma m38part240 : verify 35 29254 20 834829018808995690667919725328169099729222375650596643340317113168774370 27670 = true := by decide +kernel
lemma m38part220 : verify 35 27670 20 498241991428390402926823225244003103386973980856281579319161080808278286 18321 = true := by decide +kernel
lemma m38part200 : verify 35 18321 20 946431062820747365173037166178119207148515622477969953803587212186638546 12776 = true := by decide +kernel
lemma m38part180 : verify 35 12776 20 581696272287190673640466258308944285507284591615748853166731706427339679 10951 = true := by decide +kernel
lemma m38part160 : verify 35 10951 20 231723812824443774868874317388995322006892221030458383790519791740827467 9349 = true := by decide +kernel
lemma m38part140 : verify 35 9349 20 540696313192559156507997081074984300552356240073538971161575880976267277 8328 = true := by decide +kernel
lemma m38part120 : verify 35 8328 20 664955220549116144988757263539933859506077716737593975991685830815863973 4414 = true := by decide +kernel
lemma m38part100 : verify 35 4414 20 456838742345671617276993347133840785944914123837149815668390831616271071 2585 = true := by decide +kernel
lemma m38part80 : verify 35 2585 20 232997670369999688830157149834513839398007439614751942831490219923317602 1508 = true := by decide +kernel
lemma m38part60 : verify 35 1508 20 93278594329681984899015751368461970404884498235802887432160064949055966 608 = true := by decide +kernel
lemma m38part40 : verify 35 608 20 262303028831636248627106761697864040750516546122545635025142362463138272 231 = true := by decide +kernel
lemma m38part20 : verify 35 231 20 151039947495035587373413033446811715209410016553402781813371078856561123 56 = true := by decide +kernel
lemma m38part0 : verify 35 56 20 124268620229791424048693016488390164284167594531427314471477785337680101 0 = true := by decide +kernel
lemma bound38 : 1 + B 38 ≤ (P011.M (T 38)).card :=
  le_trans (sound 35 56 20 _ 0 325 m38part0 (sound 35 231 20 _ 56 305 m38part20 (sound 35 608 20 _ 231 285 m38part40 (sound 35 1508 20 _ 608 265 m38part60 (sound 35 2585 20 _ 1508 245 m38part80 (sound 35 4414 20 _ 2585 225 m38part100 (sound 35 8328 20 _ 4414 205 m38part120 (sound 35 9349 20 _ 8328 185 m38part140 (sound 35 10951 20 _ 9349 165 m38part160 (sound 35 12776 20 _ 10951 145 m38part180 (sound 35 18321 20 _ 12776 125 m38part200 (sound 35 27670 20 _ 18321 105 m38part220 (sound 35 29254 20 _ 27670 85 m38part240 (sound 35 45381 20 _ 29254 65 m38part260 (sound 35 46742 20 _ 45381 45 m38part280 (sound 35 73661 20 _ 46742 25 m38part300 (sound 35 75253 20 _ 73661 5 m38part320 (sound 35 75260 5 _ 75253 0 m38part340 (Nat.zero_le _))))))))))))))))))) (Finset.card_filter_le _ _)

lemma m39part360 : verify 36 75169 4 146461071336478 75030 = true := by decide +kernel
lemma m39part340 : verify 36 75030 20 286519802369244206235293725506899291681413257232245186227635045488743780 47965 = true := by decide +kernel
lemma m39part320 : verify 36 47965 20 526489382320597524749263099002360668887141527252854777132487664591739083 46957 = true := by decide +kernel
lemma m39part300 : verify 36 46957 20 862900625321725111858314058236569152418706019842461781515488070681322657 45991 = true := by decide +kernel
lemma m39part280 : verify 36 45991 20 975010186845248298584633104449270767465423733932101011746670934853183114 29645 = true := by decide +kernel
lemma m39part260 : verify 36 29645 20 778381727408819132112454386543443910640645950719281323004106970780271128 28662 = true := by decide +kernel
lemma m39part240 : verify 36 28662 20 399508728277307951038807135587420718127130266367277233331314372744124686 19363 = true := by decide +kernel
lemma m39part220 : verify 36 19363 20 637724532742829211675192764212383549891100066094084219234221023362876995 19164 = true := by decide +kernel
lemma m39part200 : verify 36 19164 20 609761491505306396910757246769575940036171932762655349674377922322195619 16724 = true := by decide +kernel
lemma m39part180 : verify 36 16724 20 1030224506839748724872092870137791596812366887671779763762952658737731335 13525 = true := by decide +kernel
lemma m39part160 : verify 36 13525 20 861647940544371995428737070608885675448672809156508825073769845694724238 10967 = true := by decide +kernel
lemma m39part140 : verify 36 10967 20 692860572369093699003381792517143562510382557226069216723140045116867683 10569 = true := by decide +kernel
lemma m39part120 : verify 36 10569 20 608898987127562338731529754987103606709149851208424861145173597516293286 4414 = true := by decide +kernel
lemma m39part100 : verify 36 4414 20 457270206830354983413643725033900106705799956290599295267443726903522016 2585 = true := by decide +kernel
lemma m39part80 : verify 36 2585 20 233429134854683054966807527734573160158893272068201422430543115210568547 1508 = true := by decide +kernel
lemma m39part60 : verify 36 1508 20 93710058814365351035666129268521291165770330689252367031212960236306911 608 = true := by decide +kernel
lemma m39part40 : verify 36 608 20 262734493316319614763757139597923361511402378575995114624195257750389217 231 = true := by decide +kernel
lemma m39part20 : verify 36 231 20 151471411979718953510063411346871035970295849006852261412423974143812068 56 = true := by decide +kernel
lemma m39part0 : verify 36 56 20 124700084714474790185343394388449485045053426984876794070530680624931046 0 = true := by decide +kernel
lemma bound39 : 1 + B 39 ≤ (P011.M (T 39)).card :=
  le_trans (sound 36 56 20 _ 0 344 m39part0 (sound 36 231 20 _ 56 324 m39part20 (sound 36 608 20 _ 231 304 m39part40 (sound 36 1508 20 _ 608 284 m39part60 (sound 36 2585 20 _ 1508 264 m39part80 (sound 36 4414 20 _ 2585 244 m39part100 (sound 36 10569 20 _ 4414 224 m39part120 (sound 36 10967 20 _ 10569 204 m39part140 (sound 36 13525 20 _ 10967 184 m39part160 (sound 36 16724 20 _ 13525 164 m39part180 (sound 36 19164 20 _ 16724 144 m39part200 (sound 36 19363 20 _ 19164 124 m39part220 (sound 36 28662 20 _ 19363 104 m39part240 (sound 36 29645 20 _ 28662 84 m39part260 (sound 36 45991 20 _ 29645 64 m39part280 (sound 36 46957 20 _ 45991 44 m39part300 (sound 36 47965 20 _ 46957 24 m39part320 (sound 36 75030 20 _ 47965 4 m39part340 (sound 36 75169 4 _ 75030 0 m39part360 (Nat.zero_le _)))))))))))))))))))) (Finset.card_filter_le _ _)

lemma m40part380 : verify 37 128158 3 25321554194 122757 = true := by decide +kernel
lemma m40part360 : verify 37 122757 20 975448289358788358805913401168075152403787620268334527330342688843494040 121396 = true := by decide +kernel
lemma m40part340 : verify 37 121396 20 426697870487752841188080858517480224886885601915602664680873140519336278 79206 = true := by decide +kernel
lemma m40part320 : verify 37 79206 20 623442455025075923842956588883695272489229508111922426094241850765947285 75114 = true := by decide +kernel
lemma m40part300 : verify 37 75114 20 511216958014508686203495496260618046375629147372225074457252874305743319 64689 = true := by decide +kernel
lemma m40part280 : verify 37 64689 20 1059145893390658770865430127578976614531860132019477034395359514177643845 46745 = true := by decide +kernel
lemma m40part260 : verify 37 46745 20 539673078105511447659611051853072710407138392026996208284161567100856726 39603 = true := by decide +kernel
lemma m40part240 : verify 37 39603 20 624428235590607348864569058728709634365690426792155303972639401908973845 28890 = true := by decide +kernel
lemma m40part220 : verify 37 28890 20 512066196385142482768241730628437005878236331087561973982363443373963603 20672 = true := by decide +kernel
lemma m40part200 : verify 37 20672 20 609316844606292574240345330080437139186625591775545484929426049871524248 17732 = true := by decide +kernel
lemma m40part180 : verify 37 17732 20 428396312853404425889177593722277891265344707654630569194875456053373004 15129 = true := by decide +kernel
lemma m40part160 : verify 37 15129 20 861202883396654661185154189272255091118353256911280924573459454669436745 13527 = true := by decide +kernel
lemma m40part140 : verify 37 13527 20 888782615292517409413202228736129449973999003575879977926450237245596642 10857 = true := by decide +kernel
lemma m40part120 : verify 37 10857 20 148505922981867930090723506486296659915796349667151857368583762653050023 4414 = true := by decide +kernel
lemma m40part100 : verify 37 4414 20 457701671315038349550294102933959427466685788744048774866496622190772961 2585 = true := by decide +kernel
lemma m40part80 : verify 37 2585 20 233860599339366421103457905634632480919779104521650902029596010497819492 1508 = true := by decide +kernel
lemma m40part60 : verify 37 1508 20 94141523299048717172316507168580611926656163142701846630265855523557856 608 = true := by decide +kernel
lemma m40part40 : verify 37 608 20 263165957801002980900407517497982682272288211029444594223248153037640162 231 = true := by decide +kernel
lemma m40part20 : verify 37 231 20 151902876464402319646713789246930356731181681460301741011476869431063013 56 = true := by decide +kernel
lemma m40part0 : verify 37 56 20 125131549199158156321993772288508805805939259438326273669583575912181991 0 = true := by decide +kernel
lemma bound40 : 1 + B 40 ≤ (P011.M (T 40)).card :=
  le_trans (sound 37 56 20 _ 0 363 m40part0 (sound 37 231 20 _ 56 343 m40part20 (sound 37 608 20 _ 231 323 m40part40 (sound 37 1508 20 _ 608 303 m40part60 (sound 37 2585 20 _ 1508 283 m40part80 (sound 37 4414 20 _ 2585 263 m40part100 (sound 37 10857 20 _ 4414 243 m40part120 (sound 37 13527 20 _ 10857 223 m40part140 (sound 37 15129 20 _ 13527 203 m40part160 (sound 37 17732 20 _ 15129 183 m40part180 (sound 37 20672 20 _ 17732 163 m40part200 (sound 37 28890 20 _ 20672 143 m40part220 (sound 37 39603 20 _ 28890 123 m40part240 (sound 37 46745 20 _ 39603 103 m40part260 (sound 37 64689 20 _ 46745 83 m40part280 (sound 37 75114 20 _ 64689 63 m40part300 (sound 37 79206 20 _ 75114 43 m40part320 (sound 37 121396 20 _ 79206 23 m40part340 (sound 37 122757 20 _ 121396 3 m40part360 (sound 37 128158 3 _ 122757 0 m40part380 (Nat.zero_le _))))))))))))))))))))) (Finset.card_filter_le _ _)

lemma m41part400 : verify 38 121990 3 39919327043 121948 = true := by decide +kernel
lemma m41part380 : verify 38 121948 20 919059247339913226317700169272626226480463292707030551838698598216905044 119419 = true := by decide +kernel
lemma m41part360 : verify 38 119419 20 1031100566510838741064882189830400942994229857358461093783110936085706378 76015 = true := by decide +kernel
lemma m41part340 : verify 38 76015 20 858608422250133390716795201815990069152533050933228905920280271307498658 75059 = true := by decide +kernel
lemma m41part320 : verify 38 75059 20 231319729526831499287641433986801549318742285789435935229539232283265429 48952 = true := by decide +kernel
lemma m41part300 : verify 38 48952 20 596409684903327685140418708561903562713621707347606874228645316162008713 47952 = true := by decide +kernel
lemma m41part280 : verify 38 47952 20 802983537745348095882322129494334345041114883596895888686568215868720031 46360 = true := by decide +kernel
lemma m41part260 : verify 38 46360 20 259789533533336182058613538287313623520441063114777067995825052819969672 31249 = true := by decide +kernel
lemma m41part240 : verify 38 31249 20 803407941294462769270615947566359477769034323621056485790277084188051795 30254 = true := by decide +kernel
lemma m41part220 : verify 38 30254 20 568673218128868481900122864538183579427749302734043940377091126739229141 24476 = true := by decide +kernel
lemma m41part200 : verify 38 24476 20 597272617112256406280032635155301916827269248744039931121048504536184585 21887 = true := by decide +kernel
lemma m41part180 : verify 38 21887 20 803846042123907936685326592710976682871860214369465801529129567965825296 17766 = true := by decide +kernel
lemma m41part160 : verify 38 17766 20 1000497758235536693444866500939126828636477483773588703978870543445276229 17567 = true := by decide +kernel
lemma m41part140 : verify 38 17567 20 1028611406067075445895663065460457888095292136968733916452953328266884067 10857 = true := by decide +kernel
lemma m41part120 : verify 38 10857 20 148937387466551296227373884386355980676682182120601336967636657940300968 4414 = true := by decide +kernel
lemma m41part100 : verify 38 4414 20 458133135799721715686944480834018748227571621197498254465549517478023906 2585 = true := by decide +kernel
lemma m41part80 : verify 38 2585 20 234292063824049787240108283534691801680664936975100381628648905785070437 1508 = true := by decide +kernel
lemma m41part60 : verify 38 1508 20 94572987783732083308966885068639932687541995596151326229318750810808801 608 = true := by decide +kernel
lemma m41part40 : verify 38 608 20 263597422285686347037057895398042003033174043482894073822301048324891107 231 = true := by decide +kernel
lemma m41part20 : verify 38 231 20 152334340949085685783364167146989677492067513913751220610529764718313958 56 = true := by decide +kernel
lemma m41part0 : verify 38 56 20 125563013683841522458644150188568126566825091891775753268636471199432936 0 = true := by decide +kernel
lemma bound41 : 1 + B 41 ≤ (P011.M (T 41)).card :=
  le_trans (sound 38 56 20 _ 0 383 m41part0 (sound 38 231 20 _ 56 363 m41part20 (sound 38 608 20 _ 231 343 m41part40 (sound 38 1508 20 _ 608 323 m41part60 (sound 38 2585 20 _ 1508 303 m41part80 (sound 38 4414 20 _ 2585 283 m41part100 (sound 38 10857 20 _ 4414 263 m41part120 (sound 38 17567 20 _ 10857 243 m41part140 (sound 38 17766 20 _ 17567 223 m41part160 (sound 38 21887 20 _ 17766 203 m41part180 (sound 38 24476 20 _ 21887 183 m41part200 (sound 38 30254 20 _ 24476 163 m41part220 (sound 38 31249 20 _ 30254 143 m41part240 (sound 38 46360 20 _ 31249 123 m41part260 (sound 38 47952 20 _ 46360 103 m41part280 (sound 38 48952 20 _ 47952 83 m41part300 (sound 38 75059 20 _ 48952 63 m41part320 (sound 38 76015 20 _ 75059 43 m41part340 (sound 38 119419 20 _ 76015 23 m41part360 (sound 38 121948 20 _ 119419 3 m41part380 (sound 38 121990 3 _ 121948 0 m41part400 (Nat.zero_le _)))))))))))))))))))))) (Finset.card_filter_le _ _)

lemma m42part420 : verify 39 315227 3 5697537574 300477 = true := by decide +kernel
lemma m42part400 : verify 39 300477 20 470634907441148572224509926052522541148085739832383110160324534608388501 197027 = true := by decide +kernel
lemma m42part380 : verify 39 197027 20 778807082110593305177743666125312727692935647250118208442681733356585560 196329 = true := by decide +kernel
lemma m42part360 : verify 39 196329 20 539248465609355632706711890368924313730866871013863991169079671811553741 122401 = true := by decide +kernel
lemma m42part340 : verify 39 122401 20 918614212619331307722970229387019039191957766451553620732341971047269213 121392 = true := by decide +kernel
lemma m42part320 : verify 39 121392 20 399515580260313146160183468798160744829201148909443768816159019352016326 76711 = true := by decide +kernel
lemma m42part300 : verify 39 76711 20 974178350079760550829160896467563872245328503164961522094875473747219489 75030 = true := by decide +kernel
lemma m42part280 : verify 39 75030 20 287814195833281372633423444396707020921878255241781166388253833822034513 49329 = true := by decide +kernel
lemma m42part260 : verify 39 49329 20 1029918780320892676106730583433561673993211647220968862402685911673963619 46389 = true := by decide +kernel
lemma m42part240 : verify 39 46389 20 232175813196831763682385719731489711649404494482968466072052257298654790 32872 = true := by decide +kernel
lemma m42part220 : verify 39 32872 20 973329111709126754240213662978822015074501963861419469208224129527984667 28662 = true := by decide +kernel
lemma m42part200 : verify 39 28662 20 400803121742951657226839092564036357488898344596850366450382072076630221 24479 = true := by decide +kernel
lemma m42part180 : verify 39 24479 20 916861800301015344199990740633609680192733738806600247779111160833157652 21891 = true := by decide +kernel
lemma m42part160 : verify 39 21891 20 888371686705933446839316517176064759682871190849488857489593751315808861 17703 = true := by decide +kernel
lemma m42part140 : verify 39 17703 20 401214057001580739289765545930287608475277007795143323008627374905213924 10857 = true := by decide +kernel
lemma m42part120 : verify 39 10857 20 149368851951234662364024262286415301437568014574050816566689553227551913 4414 = true := by decide +kernel
lemma m42part100 : verify 39 4414 20 458564600284405081823594858734078068988457453650947734064602412765274851 2585 = true := by decide +kernel
lemma m42part80 : verify 39 2585 20 234723528308733153376758661434751122441550769428549861227701801072321382 1508 = true := by decide +kernel
lemma m42part60 : verify 39 1508 20 95004452268415449445617262968699253448427828049600805828371646098059746 608 = true := by decide +kernel
lemma m42part40 : verify 39 608 20 264028886770369713173708273298101323794059875936343553421353943612142052 231 = true := by decide +kernel
lemma m42part20 : verify 39 231 20 152765805433769051920014545047048998252953346367200700209582660005564903 56 = true := by decide +kernel
lemma m42part0 : verify 39 56 20 125994478168524888595294528088627447327710924345225232867689366486683881 0 = true := by decide +kernel
lemma bound42 : 1 + B 42 ≤ (P011.M (T 42)).card :=
  le_trans (sound 39 56 20 _ 0 403 m42part0 (sound 39 231 20 _ 56 383 m42part20 (sound 39 608 20 _ 231 363 m42part40 (sound 39 1508 20 _ 608 343 m42part60 (sound 39 2585 20 _ 1508 323 m42part80 (sound 39 4414 20 _ 2585 303 m42part100 (sound 39 10857 20 _ 4414 283 m42part120 (sound 39 17703 20 _ 10857 263 m42part140 (sound 39 21891 20 _ 17703 243 m42part160 (sound 39 24479 20 _ 21891 223 m42part180 (sound 39 28662 20 _ 24479 203 m42part200 (sound 39 32872 20 _ 28662 183 m42part220 (sound 39 46389 20 _ 32872 163 m42part240 (sound 39 49329 20 _ 46389 143 m42part260 (sound 39 75030 20 _ 49329 123 m42part280 (sound 39 76711 20 _ 75030 103 m42part300 (sound 39 121392 20 _ 76711 83 m42part320 (sound 39 122401 20 _ 121392 63 m42part340 (sound 39 196329 20 _ 122401 43 m42part360 (sound 39 197027 20 _ 196329 23 m42part380 (sound 39 300477 20 _ 197027 3 m42part400 (sound 39 315227 3 _ 300477 0 m42part420 (Nat.zero_le _))))))))))))))))))))))) (Finset.card_filter_le _ _)

lemma m43part440 : verify 40 197408 4 145578125748424 197404 = true := by decide +kernel
lemma m43part420 : verify 40 197404 20 806420825557215913129958991296946516755519438585904541515597149211067164 196419 = true := by decide +kernel
lemma m43part400 : verify 40 196419 20 399529269187830416227127263827866137366491242517919171007692977416865092 123977 = true := by decide +kernel
lemma m43part380 : verify 40 123977 20 1058408789244456612507149683205558120894412105107120541037529997598046288 122977 = true := by decide +kernel
lemma m43part360 : verify 40 122977 20 858149594722460850936993869645100944653148405878237641341839839789183708 121385 = true := by decide +kernel
lemma m43part340 : verify 40 121385 20 456010046556368239458501703197381286906222286951535904694605247813855044 77643 = true := by decide +kernel
lemma m43part320 : verify 40 77643 20 721490038163768821236432200513322195011823337242089692161035768279889667 77376 = true := by decide +kernel
lemma m43part300 : verify 40 77376 20 1029932345538730980006136831335302711112935684131692624456624127774397669 74415 = true := by decide +kernel
lemma m43part280 : verify 40 74415 20 148101839702166460503995091475412452015422236520427461770013322024896330 50551 = true := by decide +kernel
lemma m43part260 : verify 40 50551 20 887091505527014258396371087650314032251758709985365815994340742155109763 47355 = true := by decide +kernel
lemma m43part240 : verify 40 47355 20 120481274058771677123976944555998218261619880805882132339217253600504467 37019 = true := by decide +kernel
lemma m43part220 : verify 40 37019 20 1113068845621798983837075115438120415612560507149210885303890874156762953 35414 = true := by decide +kernel
lemma m43part200 : verify 40 35414 20 831466616113817391701761354145801193954391277545475788974801292676983185 28746 = true := by decide +kernel
lemma m43part180 : verify 40 28746 20 1056149829840938920218242545720798680769284518669311645177995043963992400 28568 = true := by decide +kernel
lemma m43part160 : verify 40 28568 20 485454870851053779434801739731182751402747196946143466473112678668833374 17703 = true := by decide +kernel
lemma m43part140 : verify 40 17703 20 401645521486264105426415923830346929236162840248592802607680270192464869 10857 = true := by decide +kernel
lemma m43part120 : verify 40 10857 20 149800316435918028500674640186474622198453847027500296165742448514802858 4414 = true := by decide +kernel
lemma m43part100 : verify 40 4414 20 458996064769088447960245236634137389749343286104397213663655308052525796 2585 = true := by decide +kernel
lemma m43part80 : verify 40 2585 20 235154992793416519513409039334810443202436601881999340826754696359572327 1508 = true := by decide +kernel
lemma m43part60 : verify 40 1508 20 95435916753098815582267640868758574209313660503050285427424541385310691 608 = true := by decide +kernel
lemma m43part40 : verify 40 608 20 264460351255053079310358651198160644554945708389793033020406838899392997 231 = true := by decide +kernel
lemma m43part20 : verify 40 231 20 153197269918452418056664922947108319013839178820650179808635555292815848 56 = true := by decide +kernel
lemma m43part0 : verify 40 56 20 126425942653208254731944905988686768088596756798674712466742261773934826 0 = true := by decide +kernel
lemma bound43 : 1 + B 43 ≤ (P011.M (T 43)).card :=
  le_trans (sound 40 56 20 _ 0 424 m43part0 (sound 40 231 20 _ 56 404 m43part20 (sound 40 608 20 _ 231 384 m43part40 (sound 40 1508 20 _ 608 364 m43part60 (sound 40 2585 20 _ 1508 344 m43part80 (sound 40 4414 20 _ 2585 324 m43part100 (sound 40 10857 20 _ 4414 304 m43part120 (sound 40 17703 20 _ 10857 284 m43part140 (sound 40 28568 20 _ 17703 264 m43part160 (sound 40 28746 20 _ 28568 244 m43part180 (sound 40 35414 20 _ 28746 224 m43part200 (sound 40 37019 20 _ 35414 204 m43part220 (sound 40 47355 20 _ 37019 184 m43part240 (sound 40 50551 20 _ 47355 164 m43part260 (sound 40 74415 20 _ 50551 144 m43part280 (sound 40 77376 20 _ 74415 124 m43part300 (sound 40 77643 20 _ 77376 104 m43part320 (sound 40 121385 20 _ 77643 84 m43part340 (sound 40 122977 20 _ 121385 64 m43part360 (sound 40 123977 20 _ 122977 44 m43part380 (sound 40 196419 20 _ 123977 24 m43part400 (sound 40 197404 20 _ 196419 4 m43part420 (sound 40 197408 4 _ 197404 0 m43part440 (Nat.zero_le _)))))))))))))))))))))))) (Finset.card_filter_le _ _)

lemma m44part460 : verify 41 514229 5 398355138760540890 514195 = true := by decide +kernel
lemma m44part440 : verify 41 514195 20 539262156202159948101124359612887502102308980184974388002973979031718359 320395 = true := by decide +kernel
lemma m44part420 : verify 41 320395 20 651932643638748318906881025264566113335826228828142683363528885747680483 317832 = true := by decide +kernel
lemma m44part400 : verify 41 317832 20 287403267236304970826820534017258340597048534190202320958439795238714074 272430 = true := by decide +kernel
lemma m44part380 : verify 41 272430 20 1170888560248879724070775755824648167109462542059638547211019026563643537 197981 = true := by decide +kernel
lemma m44part360 : verify 41 197981 20 1110131794359058490299748315802673383295276632609635902945042508756697560 195808 = true := by decide +kernel
lemma m44part340 : verify 41 195808 20 596174423928814030928333764668202821833314118919294699493564185150027660 123977 = true := by decide +kernel
lemma m44part320 : verify 41 123977 20 861641417870433135560361357848354933177646677311525753161660754598429405 121385 = true := by decide +kernel
lemma m44part300 : verify 41 121385 20 456441511041051604781013826417384182933473923703150011693258270462249292 79208 = true := by decide +kernel
lemma m44part280 : verify 41 79208 20 917279786432158876724255641200499423522988084095657963055658958976570273 75026 = true := by decide +kernel
lemma m44part260 : verify 41 75026 20 344804576055318553362162806913842395641122036824154898293970041958635272 53141 = true := by decide +kernel
lemma m44part240 : verify 41 53141 20 972918183122542791690629530366560201012393417462715641974956162155660259 46371 = true := by decide +kernel
lemma m44part220 : verify 41 46371 20 289101793085596854857958872636947539017130434760027139227464874616744142 39605 = true := by decide +kernel
lemma m44part200 : verify 41 39605 20 971644518938680881057840628912624128920984601586066156124274728123553802 35422 = true := by decide +kernel
lemma m44part180 : verify 41 35422 20 1168782402891741667493106906711727000244959498062478849170742442340782816 28655 = true := by decide +kernel
lemma m44part160 : verify 41 28655 20 373620865879944710106905907172935270571275051641537339377643319408599647 17703 = true := by decide +kernel
lemma m44part140 : verify 41 17703 20 402076985970947471563066301730406249997048672702042282206733165479715814 10857 = true := by decide +kernel
lemma m44part120 : verify 41 10857 20 150231780920601394637325018086533942959339679480949775764795343802053803 4414 = true := by decide +kernel
lemma m44part100 : verify 41 4414 20 459427529253771814096895614534196710510229118557846693262708203339776741 2585 = true := by decide +kernel
lemma m44part80 : verify 41 2585 20 235586457278099885650059417234869763963322434335448820425807591646823272 1508 = true := by decide +kernel
lemma m44part60 : verify 41 1508 20 95867381237782181718918018768817894970199492956499765026477436672561636 608 = true := by decide +kernel
lemma m44part40 : verify 41 608 20 264891815739736445447009029098219965315831540843242512619459734186643942 231 = true := by decide +kernel
lemma m44part20 : verify 41 231 20 153628734403135784193315300847167639774725011274099659407688450580066793 56 = true := by decide +kernel
lemma m44part0 : verify 41 56 20 126857407137891620868595283888746088849482589252124192065795157061185771 0 = true := by decide +kernel
lemma bound44 : 1 + B 44 ≤ (P011.M (T 44)).card :=
  le_trans (sound 41 56 20 _ 0 445 m44part0 (sound 41 231 20 _ 56 425 m44part20 (sound 41 608 20 _ 231 405 m44part40 (sound 41 1508 20 _ 608 385 m44part60 (sound 41 2585 20 _ 1508 365 m44part80 (sound 41 4414 20 _ 2585 345 m44part100 (sound 41 10857 20 _ 4414 325 m44part120 (sound 41 17703 20 _ 10857 305 m44part140 (sound 41 28655 20 _ 17703 285 m44part160 (sound 41 35422 20 _ 28655 265 m44part180 (sound 41 39605 20 _ 35422 245 m44part200 (sound 41 46371 20 _ 39605 225 m44part220 (sound 41 53141 20 _ 46371 205 m44part240 (sound 41 75026 20 _ 53141 185 m44part260 (sound 41 79208 20 _ 75026 165 m44part280 (sound 41 121385 20 _ 79208 145 m44part300 (sound 41 123977 20 _ 121385 125 m44part320 (sound 41 195808 20 _ 123977 105 m44part340 (sound 41 197981 20 _ 195808 85 m44part360 (sound 41 272430 20 _ 197981 65 m44part380 (sound 41 317832 20 _ 272430 45 m44part400 (sound 41 320395 20 _ 317832 25 m44part420 (sound 41 514195 20 _ 320395 5 m44part440 (sound 41 514229 5 _ 514195 0 m44part460 (Nat.zero_le _))))))))))))))))))))))))) (Finset.card_filter_le _ _)

lemma m45part480 : verify 42 319552 7 7596681152367249638606993 319413 = true := by decide +kernel
lemma m45part460 : verify 42 319413 20 941422444203635990153054419366770439963126667426827700832391918914206166 318188 = true := by decide +kernel
lemma m45part440 : verify 42 318188 20 596194925599032411560810522685305066728390283162300515153325238043972867 300100 = true := by decide +kernel
lemma m45part420 : verify 42 300100 20 91747508063804647414181973078929169608401236317373179205795146296265099 199004 = true := by decide +kernel
lemma m45part400 : verify 42 199004 20 833603084802482916788940479764915912843516669600550981720225291907649944 196651 = true := by decide +kernel
lemma m45part380 : verify 42 196651 20 568588043878663446669441223249204863014344729280565031062330785475156761 170345 = true := by decide +kernel
lemma m45part360 : verify 42 170345 20 1198057553434392819235090136482468522483111433966766512250599418619545613 125573 = true := by decide +kernel
lemma m45part340 : verify 42 125573 20 917320133432938113054428557627629163769869593620953834337133388084384998 121448 = true := by decide +kernel
lemma m45part320 : verify 42 121448 20 232620968280248065527545872863916059917958171254668011689674095340997270 84374 = true := by decide +kernel
lemma m45part300 : verify 42 84374 20 1223065428102507186322635859486528432836138813299332768879717256609446220 81785 = true := by decide +kernel
lemma m45part280 : verify 42 81785 20 972931340476964390576592029268991769940483036425884628065074830025318940 75038 = true := by decide +kernel
lemma m45part260 : verify 42 75038 20 457311278626556915273267426382891372282150037836182281621074084182117010 57691 = true := by decide +kernel
lemma m45part240 : verify 42 57691 20 1112664424748203396988583516970975360788653874882750010057654268887340999 57293 = true := by decide +kernel
lemma m45part220 : verify 42 57293 20 1028624691101963957385965439092122818713468915848394598139532448219867665 46457 = true := by decide +kernel
lemma m45part200 : verify 42 46457 20 775702390316920741512087283624774083733464927764296169389135249691408848 46279 = true := by decide +kernel
lemma m45part180 : verify 42 46279 20 1084131007105936421351608306073759038766646335455782959671555169092510433 28655 = true := by decide +kernel
lemma m45part160 : verify 42 28655 20 374052330364628076243556285072994591332160884094986818976696214695850592 17703 = true := by decide +kernel
lemma m45part140 : verify 42 17703 20 402508450455630837699716679630465570757934505155491761805786060766966759 10857 = true := by decide +kernel
lemma m45part120 : verify 42 10857 20 150663245405284760773975395986593263720225511934399255363848239089304748 4414 = true := by decide +kernel
lemma m45part100 : verify 42 4414 20 459858993738455180233545992434256031271114951011296172861761098627027686 2585 = true := by decide +kernel
lemma m45part80 : verify 42 2585 20 236017921762783251786709795134929084724208266788898300024860486934074217 1508 = true := by decide +kernel
lemma m45part60 : verify 42 1508 20 96298845722465547855568396668877215731085325409949244625530331959812581 608 = true := by decide +kernel
lemma m45part40 : verify 42 608 20 265323280224419811583659406998279286076717373296691992218512629473894887 231 = true := by decide +kernel
lemma m45part20 : verify 42 231 20 154060198887819150329965678747226960535610843727549139006741345867317738 56 = true := by decide +kernel
lemma m45part0 : verify 42 56 20 127288871622574987005245661788805409610368421705573671664848052348436716 0 = true := by decide +kernel
lemma bound45 : 1 + B 45 ≤ (P011.M (T 45)).card :=
  le_trans (sound 42 56 20 _ 0 467 m45part0 (sound 42 231 20 _ 56 447 m45part20 (sound 42 608 20 _ 231 427 m45part40 (sound 42 1508 20 _ 608 407 m45part60 (sound 42 2585 20 _ 1508 387 m45part80 (sound 42 4414 20 _ 2585 367 m45part100 (sound 42 10857 20 _ 4414 347 m45part120 (sound 42 17703 20 _ 10857 327 m45part140 (sound 42 28655 20 _ 17703 307 m45part160 (sound 42 46279 20 _ 28655 287 m45part180 (sound 42 46457 20 _ 46279 267 m45part200 (sound 42 57293 20 _ 46457 247 m45part220 (sound 42 57691 20 _ 57293 227 m45part240 (sound 42 75038 20 _ 57691 207 m45part260 (sound 42 81785 20 _ 75038 187 m45part280 (sound 42 84374 20 _ 81785 167 m45part300 (sound 42 121448 20 _ 84374 147 m45part320 (sound 42 125573 20 _ 121448 127 m45part340 (sound 42 170345 20 _ 125573 107 m45part360 (sound 42 196651 20 _ 170345 87 m45part380 (sound 42 199004 20 _ 196651 67 m45part400 (sound 42 300100 20 _ 199004 47 m45part420 (sound 42 318188 20 _ 300100 27 m45part440 (sound 42 319413 20 _ 318188 7 m45part460 (sound 42 319552 7 _ 319413 0 m45part480 (Nat.zero_le _)))))))))))))))))))))))))) (Finset.card_filter_le _ _)

lemma m46part500 : verify 43 833006 9 213961004853316828732702390629148 832043 = true := by decide +kernel
lemma m46part480 : verify 43 832043 20 483651148090338528437610766931657485675607120335193636474792235867388764 711634 = true := by decide +kernel
lemma m46part460 : verify 43 711634 20 1226978943257717122562265766311488791917027779054159791681813162301126541 515821 = true := by decide +kernel
lemma m46part440 : verify 43 515821 20 946160546456038637733343819159975237806175431005049265158602284598150372 514140 = true := by decide +kernel
lemma m46part420 : verify 43 514140 20 259823760030170162146452921588990559174645989179666761149942829352819157 320539 = true := by decide +kernel
lemma m46part400 : verify 43 320539 20 1193822207102406314563559846653761013088761944934691099141585449364902556 317819 = true := by decide +kernel
lemma m46part380 : verify 43 317819 20 484500386460972325002401747499409099689631055043205602101848255203747501 211545 = true := by decide +kernel
lemma m46part360 : verify 43 211545 20 1197619317242767995459218274534045389057998060564378741402534351799400071 199989 = true := by decide +kernel
lemma m46part340 : verify 43 199989 20 1113500281065935041858865114109742171391540152172897219570253857648649576 194821 = true := by decide +kernel
lemma m46part320 : verify 43 194821 20 148547025545164356935485942020459263081721920839907995360937721062812044 128150 = true := by decide +kernel
lemma m46part300 : verify 43 128150 20 1001024357132335188320572693038699187888008481199764961041361212848075812 121372 = true := by decide +kernel
lemma m46part280 : verify 43 121372 20 261097617586119216177320073621259426693122449141765024388310113938884749 85969 = true := by decide +kernel
lemma m46part260 : verify 43 85969 20 888412751818901239595449450508009432704312429176687263062172386498583319 75024 = true := by decide +kernel
lemma m46part240 : verify 43 75024 20 373634556478677645815415682405298866862616545434801705655998465285871821 64079 = true := by decide +kernel
lemma m46part220 : verify 43 64079 20 654615788386060436375852937048380428111238496374557564911629889363036950 57313 = true := by decide +kernel
lemma m46part200 : verify 43 57313 20 943626515259639169378188046475810985500103727082971774867754603888653090 46367 = true := by decide +kernel
lemma m46part180 : verify 43 46367 20 318009857768124739089394979005979397748601139950522662631346079859356386 28655 = true := by decide +kernel
lemma m46part160 : verify 43 28655 20 374483794849311442380206662973053912093046716548436298575749109983101537 17703 = true := by decide +kernel
lemma m46part140 : verify 43 17703 20 402939914940314203836367057530524891518820337608941241404838956054217704 10857 = true := by decide +kernel
lemma m46part120 : verify 43 10857 20 151094709889968126910625773886652584481111344387848734962901134376555693 4414 = true := by decide +kernel
lemma m46part100 : verify 43 4414 20 460290458223138546370196370334315352032000783464745652460813993914278631 2585 = true := by decide +kernel
lemma m46part80 : verify 43 2585 20 236449386247466617923360173034988405485094099242347779623913382221325162 1508 = true := by decide +kernel
lemma m46part60 : verify 43 1508 20 96730310207148913992218774568936536491971157863398724224583227247063526 608 = true := by decide +kernel
lemma m46part40 : verify 43 608 20 265754744709103177720309784898338606837603205750141471817565524761145832 231 = true := by decide +kernel
lemma m46part20 : verify 43 231 20 154491663372502516466616056647286281296496676180998618605794241154568683 56 = true := by decide +kernel
lemma m46part0 : verify 43 56 20 127720336107258353141896039688864730371254254159023151263900947635687661 0 = true := by decide +kernel
lemma bound46 : 1 + B 46 ≤ (P011.M (T 46)).card :=
  le_trans (sound 43 56 20 _ 0 489 m46part0 (sound 43 231 20 _ 56 469 m46part20 (sound 43 608 20 _ 231 449 m46part40 (sound 43 1508 20 _ 608 429 m46part60 (sound 43 2585 20 _ 1508 409 m46part80 (sound 43 4414 20 _ 2585 389 m46part100 (sound 43 10857 20 _ 4414 369 m46part120 (sound 43 17703 20 _ 10857 349 m46part140 (sound 43 28655 20 _ 17703 329 m46part160 (sound 43 46367 20 _ 28655 309 m46part180 (sound 43 57313 20 _ 46367 289 m46part200 (sound 43 64079 20 _ 57313 269 m46part220 (sound 43 75024 20 _ 64079 249 m46part240 (sound 43 85969 20 _ 75024 229 m46part260 (sound 43 121372 20 _ 85969 209 m46part280 (sound 43 128150 20 _ 121372 189 m46part300 (sound 43 194821 20 _ 128150 169 m46part320 (sound 43 199989 20 _ 194821 149 m46part340 (sound 43 211545 20 _ 199989 129 m46part360 (sound 43 317819 20 _ 211545 109 m46part380 (sound 43 320539 20 _ 317819 89 m46part400 (sound 43 514140 20 _ 320539 69 m46part420 (sound 43 515821 20 _ 514140 49 m46part440 (sound 43 711634 20 _ 515821 29 m46part460 (sound 43 832043 20 _ 711634 9 m46part480 (sound 43 833006 9 _ 832043 0 m46part500 (Nat.zero_le _))))))))))))))))))))))))))) (Finset.card_filter_le _ _)

/-- The explicit family beats both terms of the Wu–Tang–Dong bound from order five. -/
theorem main_theorem (m : ℕ) (hm : 5 ≤ m) :
    P011.h m ≥ (P011.M (A m)).card ∧
    (P011.M (A m)).card ≥ 1 + B m := by
  constructor
  · exact Finset.le_sup (f := fun X : P011.Binary m => (P011.M X).card)
      (Finset.mem_univ (A m))
  by_cases h : 47 ≤ m
  · exact large m h
  by_cases h7 : 7 ≤ m
  · rw [A, if_pos (show m ≤ 46 by omega)]
    rcases (show m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 ∨ m = 26 ∨ m = 27 ∨ m = 28 ∨ m = 29 ∨ m = 30 ∨ m = 31 ∨ m = 32 ∨ m = 33 ∨ m = 34 ∨ m = 35 ∨ m = 36 ∨ m = 37 ∨ m = 38 ∨ m = 39 ∨ m = 40 ∨ m = 41 ∨ m = 42 ∨ m = 43 ∨ m = 44 ∨ m = 45 ∨ m = 46 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bound7
    · exact bound8
    · exact bound9
    · exact bound10
    · exact bound11
    · exact bound12
    · exact bound13
    · exact bound14
    · exact bound15
    · exact bound16
    · exact bound17
    · exact bound18
    · exact bound19
    · exact bound20
    · exact bound21
    · exact bound22
    · exact bound23
    · exact bound24
    · exact bound25
    · exact bound26
    · exact bound27
    · exact bound28
    · exact bound29
    · exact bound30
    · exact bound31
    · exact bound32
    · exact bound33
    · exact bound34
    · exact bound35
    · exact bound36
    · exact bound37
    · exact bound38
    · exact bound39
    · exact bound40
    · exact bound41
    · exact bound42
    · exact bound43
    · exact bound44
    · exact bound45
    · exact bound46
  rcases (show m = 5 ∨ m = 6 by omega) with rfl | rfl
  · simpa only [counts_five.1, counts_five.2] using (show 8 ≥ 1 + 7 by decide)
  · rw [counts_six.1, counts_six.2]
    decide

end P020
