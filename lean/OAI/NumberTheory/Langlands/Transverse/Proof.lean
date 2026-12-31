module

public import OAI.NumberTheory.Langlands.Transverse.Finite
public import OAI.NumberTheory.Langlands.Transverse.Envelope
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Finite projection estimate, proof

Use Cauchy rows throughout. The proof tracks all punctured
subcases (retaining columns s); apply a new constraint at each tensor position,
using balance against the current coordinate image which has this position free.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac
open bipro

namespace StepsMDS

variable {C : Ac.{0}} {P : PP C}

theorem pre_sum {X Y : C} {K : P.pred X} {B : P.pred Y}
    {ι : Type} {f : ι → Mor X Y} (h : ∀ i, K ≤ P.pre (f i) B)
    (s : Finset ι) : K ≤ P.pre (∑ i ∈ s, f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (le_inf (h i) ih).trans (P.le_pre_add _ _ _)

abbrev cons (ι : Type) (X : C) : ι → C := fun _ => X

variable [QLinear C] {X : C}
variable {ι κ : Type} [Fintype ι] [Fintype κ] {A : Matrix κ ι ℚ}

theorem mds_vanish (ha : MDS A) {s : Finset ι} (hs : s.card ≤ Fintype.card κ)
    {K : P.pred (bipro (cons ι X))} (hm : K ≤ P.pre (scalar X A) ⊥)
    (hk : ∀ i ∉ s, K ≤ P.pre (proj _ i) ⊥) : K = ⊥ := by
  classical
  let I : Matrix ι ι ℚ := 1
  have hc := ha inferInstance s hs
  let R : Matrix ι κ ℚ := Matrix.of fun j => (hc (I j)).choose
  let e := scalar X (I - R * A)
  have he (i) (hi : i ∈ s) : incl _ i ≫ₐ e = 0 := by
    apply ext_in
    intro j
    have he' : (I - R * A) j i = 0 := by
      have hri : (R * A) j i = I j i := (hc (I j)).choose_spec i hi
      rw [Matrix.sub_apply, hri, sub_self]
    rw [Mor.seq_assoc, ← entry, entry_scalar, he', zero_smul, Mor.zero_seq]
  have herr : K ≤ P.pre e ⊥ := by
    rw [← Mor.aid_seq e, ← total, Mor.sum_seq]
    apply pre_sum
    intro i
    rw [Mor.seq_assoc]
    by_cases hi : i ∈ s
    · rw [he i hi, Mor.seq_zero, P.pre_zero]
      exact le_top
    rw [P.pre_seq]
    exact (hk i hi).trans (P.pre_mono _ bot_le)
  have hid : e + (scalar X A ≫ₐ scalar X R) = aid _ := by
    rw [← scalar_mul, ← scalar_add, sub_add_cancel, scalar_one]
  apply bot_unique
  rw [← P.pre_aid ⊥, ← hid]
  apply le_trans _ (P.le_pre_add _ _ _)
  rw [P.pre_seq]
  exact le_inf herr (hm.trans (P.pre_mono _ bot_le))

theorem mds_bound (ha : MDS A) {L : P.Length} (hl : L.Mono)
    (s : Finset ι) {K : P.pred (bipro (cons ι X))}
    (hm : K ≤ P.pre (scalar X A) ⊥)
    (hk : ∀ i ∉ s, K ≤ P.pre (proj _ i) ⊥) :
    L K ≤ L (⊤ : P.pred X) * max (s.card - (Fintype.card κ : ℝ)) 0 := by
  classical
  induction s using Finset.induction_on generalizing K with
  | empty =>
    rw [mds_vanish ha (by simp) hm hk]
    simp
  | @insert i s hi ih =>
    by_cases hs : (insert i s).card ≤ Fintype.card κ
    · have hs' : ((insert i s).card : ℝ) ≤ Fintype.card κ := by exact_mod_cast hs
      rw [mds_vanish ha hs hm hk, L.bot, max_eq_right (sub_nonpos.mpr hs'), mul_zero]
    rw [Finset.card_insert_of_notMem hi] at hs ⊢
    have hs0 : Fintype.card κ ≤ s.card := by omega
    have hs' : (Fintype.card κ : ℝ) ≤ s.card := by exact_mod_cast hs0
    rw [Nat.cast_add, Nat.cast_one, max_eq_left (by linarith)]
    rw [L.add (proj _ i) K]
    have hsK (j) (hj : j ∉ s) : K ⊓ P.pre (proj _ i) ⊥ ≤ P.pre (proj _ j) ⊥ := by
      by_cases hji : j = i
      · rw [hji]; exact inf_le_right
      · exact inf_le_left.trans (hk j (by simpa [hji] using hj))
    apply le_trans (add_le_add (ih (inf_le_left.trans hm) hsK) (hl le_top))
    rw [max_eq_left (sub_nonneg.mpr hs')]
    linear_combination

/-- Kernel of the scalar system within coordinate constraints. -/
def block (A : Matrix κ ι ℚ) (u : ι → P.pred X) : P.pred (bipro (cons ι X)) :=
  P.pre (scalar X A) ⊥ ⊓ Finset.univ.inf (fun i => P.pre (proj _ i) (u i))

theorem block_pre (A : Matrix κ ι ℚ) (u : ι → P.pred X) :
    block A u ≤ P.pre (scalar X A) ⊥ := inf_le_left

theorem block_coord (A : Matrix κ ι ℚ) (u : ι → P.pred X) (i) :
    block A u ≤ P.pre (proj _ i) (u i) :=
  inf_le_right.trans (Finset.inf_le (Finset.mem_univ i))

theorem le_block {u : ι → P.pred X} {K : P.pred (bipro (cons ι X))}
    (hp : K ≤ P.pre (scalar X A) ⊥)
    (hu : ∀ i, K ≤ P.pre (proj _ i) (u i)) :
    K ≤ block A u :=
  le_inf hp (Finset.le_inf (fun i _ => hu i))

variable [Tensor C] {T : TensorPP P.toRawPP}

abbrev times (ι : Type) [Fintype ι] (X Y : C) :
    IsoA (bipro (cons ι X) ⊗ₒ Y) (bipro (cons ι (X ⊗ₒ Y))) :=
  (tRight Y).biproIso _

omit [QLinear C] in
theorem times_proj (Y : C) (i : ι) :
    (times ι X Y).hom ≫ₐ proj _ i = proj _ i ▷ₐ Y :=
  (tRight Y).biproIso_hom_proj _ i

theorem cyl_block (T : TensorPP P.toRawPP) (Y : C) (u : ι → P.pred X) :
    T.cyl Y (block A u) =
      P.pre (times ι X Y).hom (block A (fun i => T.cyl Y (u i))) := by
  rw [block, block, T.cyl_inf, P.pre_inf]
  apply congrArg₂ (· ⊓ ·)
  · have hf : scalar X A ▷ₐ Y ≫ₐ (times κ X Y).hom =
        (times ι X Y).hom ≫ₐ scalar (X ⊗ₒ Y) A :=
      (tRight Y).biproIso_scalar _ A
    rw [T.cyl_pre, T.cyl_bot, ← P.pre_seq, ← hf, P.pre_seq, P.pre_hom_bot]
  · classical
    generalize (Finset.univ : Finset ι) = s
    induction s using Finset.induction_on with
    | empty => rw [Finset.inf_empty, Finset.inf_empty, T.cyl_top, P.pre_top]
    | @insert i s _ ih =>
      rw [Finset.inf_insert, Finset.inf_insert, T.cyl_inf, P.pre_inf, ih, T.cyl_pre,
        ← P.pre_seq, times_proj]

variable {r : C → ℝ} {L : P.Length} {θ η : ℝ}

omit [QLinear C] in
/-- One step. K is old solution space; f extracts the coordinate due to be
constrained. Charge the length lost to this coordinate from its kernel and
image separately, applying balance to the latter. -/
theorem recurrence {D : P.pred X} (h : Eval r T L) (hb : Balanced r T L D (θ * r X) η)
    (hθ : θ ≤ 1) {B B' : C} (f : Mor B' B)
    {K K₀ : P.pred B'} (h₀ : K ⊓ P.pre f ⊥ ≤ K₀)
    {J : P.pred (B' ⊗ₒ X)} (hJ : J ≤ T.cyl X K)
    (hf : J ≤ P.pre (f ▷ₐ X) (T.lcyl B D)) :
    L J ≤ (θ * L K + (1 - θ) * L K₀) * r X + η * r B := by
  let g := f ▷ₐ X
  have hk : J ⊓ P.pre g ⊥ ≤ T.cyl X (K ⊓ P.pre f ⊥) := by
    rw [T.cyl_inf, T.cyl_pre, T.cyl_bot]
    exact inf_le_inf hJ le_rfl
  have him : P.map g J ≤ T.rect (P.map f K) D := by
    rw [TensorPP.rect, T.cyl_map]
    exact le_inf (P.map_mono _ hJ) (P.map_le_iff.mpr hf)
  have hk' := h.mono (T.cyl_mono X h₀)
  rw [L.add g J]
  apply le_trans (add_le_add (h.mono hk) ((h.mono him).trans (hb _ _)))
  rw [h.cyl]
  rw [h.cyl, h.cyl] at hk'
  rw [L.add f K]
  have hq : 0 ≤ 1 - θ := sub_nonneg.mpr hθ
  linear_combination (1 - θ) * hk'

theorem block_step {D : P.pred X} (h : Eval r T L) (hb : Balanced r T L D (θ * r X) η)
    (hθ : θ ≤ 1) {B : C} (i : ι)
    (u u₀ : ι → P.pred B) (v : ι → P.pred (B ⊗ₒ X))
    (hu : ∀ j, j ≠ i → u j ≤ u₀ j)
    (hv : ∀ j, v j ≤ T.cyl X (u j)) (hi : v i ≤ T.lcyl B D) :
    L (block A v) ≤
      (θ * L (block A u) + (1 - θ) * L (block A u₀)) * r X + η * r B := by
  rw [← h.map_inv (times ι B X), P.map_inv]
  refine recurrence h hb hθ (proj _ i) ?_ ?_ ?_
  · refine le_block (inf_le_left.trans (block_pre _ _)) (fun j => ?_)
    by_cases hji : j = i
    · rw [hji]; exact inf_le_right.trans (P.pre_mono _ bot_le)
    exact inf_le_left.trans ((block_coord _ _ _).trans (P.pre_mono _ (hu _ hji)))
  · rw [cyl_block]
    exact P.pre_mono _ (le_block (block_pre _ _) fun j =>
      (block_coord _ _ _).trans (P.pre_mono _ (hv j)))
  · rw [← times_proj, P.pre_seq]
    exact P.pre_mono _ ((block_coord _ _ _).trans (P.pre_mono _ hi))

section

variable (T) (D : P.pred X) (N : C)

/-- Constraint on coordinate i, after j tensor steps. -/
def fixed (j i : ℕ) : P.pred (cell X N j) :=
  if hi : i < j then
    P.map (seat X N ⟨i, hi⟩).hom (T.cyl (cell X N (j-1)) D)
  else ⊤

omit [QLinear C] in
theorem fixed_here (j : ℕ) : fixed T D N (j+1) j = T.lcyl (cell X N j) D := by
  rw [fixed, dite_eq_left (Nat.lt_succ_self j)]
  cases j with
  | zero => rfl
  | succ j => erw [seat, dite_eq_right (lt_irrefl _)]; rfl

omit [QLinear C] in
theorem fixed_cyl (j i : ℕ) :
    fixed T D N (j+1) i ≤ T.cyl X (fixed T D N j i) := by
  by_cases hi : i < j
  · have hi' := Nat.lt_succ_of_lt hi
    rw [fixed, fixed, dite_eq_left hi', dite_eq_left hi]
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero i hi)
    | succ j =>
      erw [seat, dite_eq_left hi, IsoA.trans_hom]
      apply le_of_eq
      let f : Mor (X ⊗ₒ cell X N j) (cell X N (j+1)) := (seat X N ⟨i, hi⟩).hom
      change P.map ((tAssoc _ _ _).inv ≫ₐ f ▷ₐ X) (T.cyl (cell X N j ⊗ₒ X) D) =
        T.cyl X (P.map f (T.cyl _ D))
      rw [T.cyl_map, P.map_seq, ← (P.map_hom_eq_iff _).mp (T.cyl_assoc D (cell X N j) X)]
  · conv =>
      rhs
      rw [fixed, dite_eq_right hi, T.cyl_top]
    exact le_top

end

section

variable {n : ℕ} (T) (D : ℕ → P.pred X) (N : C)

/-- All coordinate constraints: supported in s, and imposing D on each of
the first j coordinates in its respective position. -/
def slots (j : ℕ) (s : Finset (Fin n)) (i : Fin n) : P.pred (cell X N j) :=
  if i ∈ s then fixed T (D i) N j i else ⊥

theorem slots_step {A : Matrix κ (Fin n) ℚ}
    (h : Eval r T L) {j : ℕ} (hb : Balanced r T L (D j) (θ * r X) η)
    (hθ : θ ≤ 1) (hj : j < n) (s : Finset (Fin n)) :
    L (block A (slots T D N (j+1) s)) ≤
      (θ * L (block A (slots T D N j s)) +
       (1 - θ) * L (block A (slots T D N j (s.erase ⟨j, hj⟩)))) * r X +
      η * r (cell X N j) := by
  refine block_step h hb hθ (B := cell X N j) ⟨j, hj⟩
    (slots T D N j s) (slots T D N j _) (slots T D N (j+1) s) ?_ ?_ ?_
  · intro i hi
    simp [slots, hi]
  · intro i
    by_cases hi : i ∈ s
    · rw [slots, slots, ite_eq_left hi, ite_eq_left hi]
      exact fixed_cyl T (D i) N j i
    · rw [slots, ite_eq_right hi]; exact bot_le
  · rw [slots]
    split
    · exact (fixed_here T (D j) N j).le
    · exact bot_le

end

def drift (j : ℕ) (t : ℕ → ℝ) := ∑ i ∈ Finset.range j, (1 - t i)

def noiseVar (j : ℕ) (t : ℕ → ℝ) := ∑ i ∈ Finset.range j, t i * (1 - t i)

variable {t : ℕ → ℝ}

def potential (t : ℕ → ℝ) (s k : ℝ) (j : ℕ) :=
  envelope (s - k - drift j t) (noiseVar j t)

theorem variance_nn (j : ℕ) (hp : ∀ i, 0 ≤ t i) (hq : ∀ i, t i ≤ 1) :
    0 ≤ noiseVar j t :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sub_nonneg.mpr (hq i))

theorem potential_step (j : ℕ) (s k : ℝ) (hp : ∀ i, 0 ≤ t i) (hq : ∀ i, t i ≤ 1) :
    t j * potential t s k j + (1 - t j) * potential t (s - 1) k j ≤
      potential t s k (j+1) := by
  unfold potential
  rw [show s - 1 - k - drift j t = s - k - drift j t - 1 by ring]
  apply le_trans (envelope_step _ (hp j) (hq j) (variance_nn _ hp hq))
  unfold drift noiseVar
  rw [Finset.sum_range_succ, Finset.sum_range_succ, sub_add_eq_sub_sub]

omit [QLinear C] in
theorem adj (hw : Weighting r) (X N : C) (j : ℕ) :
    j * r (cell X N (j-1)) * r X = (j : ℝ) * r (cell X N j) := by
  cases j with
  | zero => simp
  | succ j => rw [Nat.succ_sub_one]; exact (mul_assoc _ _ _).trans (congrArg _ (hw.mul _ _).symm)

variable {n : ℕ}

/-- Inductive bound on the solution space of a punctured problem. -/
theorem bound {D : ℕ → P.pred X} {A : Matrix κ (Fin n) ℚ}
    (ha : MDS A) (hw : Weighting r)
    (h : Eval r T L) (hb : ∀ i, Balanced r T L (D i) (t i * r X) η)
    (hp : ∀ i, 0 ≤ t i) (hq : ∀ i, t i ≤ 1) (N : C)
    {j : ℕ} (hj : j ≤ n) (s : Finset (Fin n))
    (hs : ∀ i : Fin n, i.val < j → i ∈ s) :
    L (block A (slots T D N j s)) ≤
      scale L * r (cell X N j) * potential t s.card (Fintype.card κ) j +
      j * r (cell X N (j-1)) * η := by
  induction j generalizing s with
  | zero =>
    simp only [potential, drift, noiseVar, Finset.range_zero, Finset.sum_empty,
       Nat.cast_zero, zero_mul, sub_zero, add_zero, envelope_zero]
    rw [← h.top]
    refine mds_bound ha h.mono s (block_pre _ _) fun i hi => ?_
    apply (block_coord _ _ i).trans (P.pre_mono _ ?_)
    rw [slots, ite_eq_right hi]
  | succ j ih =>
    let i : Fin n := ⟨j, hj⟩
    apply le_trans (slots_step T D N h (hb j) (hq j) hj s)
    have hs1 (t : Fin n) (ht : t.val < j) := hs t (Nat.lt_succ_of_lt ht)
    have hs2 (t : Fin n) (ht : t.val < j) : t ∈ s.erase i :=
      Finset.mem_erase.mpr ⟨ne_of_apply_ne Fin.val ht.ne, hs1 t ht⟩

    have hj' := Nat.le_of_succ_le hj
    have b := add_le_add
      (mul_le_mul_of_nonneg_left (ih hj' _ hs1) (hp j))
      (mul_le_mul_of_nonneg_left (ih hj' _ hs2) (sub_nonneg.mpr (hq j)))
    have hi := hs i (Nat.lt_succ_self j)
    rw [Finset.card_erase_of_mem hi,
      Nat.cast_sub (Finset.card_pos.mpr ⟨i, hi⟩), Nat.cast_one] at b
    apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_right b (hw.nonneg X)) _)
    have pot := mul_le_mul_of_nonneg_left
      (potential_step j s.card (Fintype.card κ) hp hq)
      (mul_nonneg h.scale_nonneg (hw.nonneg (cell X N (j+1))))
    have rm : r (cell X N (j+1)) = r (cell X N j) * r X := hw.mul _ _
    rw [rm] at pot
    rw [rm, Nat.succ_sub_one, Nat.cast_succ]
    linear_combination pot + η * adj hw X N j

variable {D : P.pred X}

theorem potential_final (hp : 0 ≤ θ) (hq : θ ≤ 1) (hn : 0 < n) (k : ℝ) :
    potential (fun _ => θ) n k n ≤ n * (max (θ - k / n) 0 + noise n θ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  apply le_trans (envelope_bound _
    (variance_nn (t := fun _ => θ) n (fun _ => hp) (fun _ => hq)))
  simp only [drift, noiseVar, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [show (n:ℝ) - k - n * (1 - θ) = n * (θ - k / n) by field_simp; ring]
  rw [mul_add (n:ℝ), mul_max_of_nonneg _ _ hn'.le, mul_zero]
  unfold noise
  rw [show (n:ℝ)*(θ * (1 - θ)) = (n:ℝ)^2 * (θ * (1-θ) / n) by field_simp]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn'.le]
  linear_combination

theorem bound_final {A : Matrix κ (Fin n) ℚ}
    (ha : MDS A) (hw : Weighting r)
    (h : Eval r T L) (hb : Balanced r T L D (θ * r X) η)
    (hp : 0 ≤ θ) (hq : θ ≤ 1) (N : C) (hn : 0 < n) :
    L (block A (slots T (fun _ => D) N n Finset.univ)) ≤
      (η + scale L * (r X * (max (θ - Fintype.card κ / n) 0 + noise n θ))) *
      r (battery X N n) := by
  apply le_trans (bound (D := fun _ => D) (t := fun _ => θ) ha hw h
    (fun _ => hb) (fun _ => hp) (fun _ => hq) N (le_refl n) _ (by simp))
  rw [Finset.card_univ, Fintype.card_fin]
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (potential_final hp hq hn _) (mul_nonneg h.scale_nonneg (hw.nonneg _))) _)
  rw [battery, hw.copies, Fintype.card_fin]
  linear_combination
    -(scale L * (max (θ - Fintype.card κ / n) 0 + noise n θ)) * adj hw X N n

theorem readout_factor (X N : C) (e : κ → Fin n) :
    readout X N e =
      (seatAll X N n).hom ≫ₐ scalar _ (Matrix.of fun i => cauchy (e i)) := by
  dsimp only [readout, scatter, IsoA.trans_hom, mix]
  rw [Mor.seq_assoc]
  refine Mor.pre _ (bipro.ext fun j i => ?_)
  rw [entry_scalar, entry, Mor.seq_assoc, lift_proj, ← entry, entry_scalar]
  rfl

omit [QLinear C] in
theorem seatAll_proj (X N : C) (i : Fin n) :
    (seatAll X N n).hom ≫ₐ proj _ i =
    X ◁ₐ proj _ i ≫ₐ (seat X N i).hom := by
  dsimp only [seatAll, IsoA.trans_hom, bipro.iso_hom]
  rw [Mor.seq_assoc, map_proj, AF.biproIso_hom_proj_seq]
  rfl

theorem readout_block (T : TensorPP P.toRawPP) (D : P.pred X) (N : C)
    (e : κ → Fin n) :
    P.map (seatAll X N n).hom
        (T.cyl (battery X N n) D ⊓ P.pre (readout X N e) ⊥) ≤
      block (Matrix.of fun i => cauchy (e i)) (slots T (fun _ => D) N n Finset.univ) := by
  refine le_block ?_ (fun i => ?_)
  · rw [P.map_le_iff, ← P.pre_seq, ← readout_factor]
    exact inf_le_right
  · rw [P.map_le_iff, ← P.pre_seq, seatAll_proj,
      slots, ite_eq_left (Finset.mem_univ i), fixed, dite_eq_left i.isLt]
    apply le_trans inf_le_left
    rw [← P.map_le_iff, P.map_seq]
    exact P.map_mono _ (T.cyl_nat _ D)

end StepsMDS

theorem finiteAPI : FiniteAPI where
  projection := by
    intro C _ _ r hw X N n hn κ _ e he θ hp hq P T L h D η hb
    rw [← h.map_hom (seatAll X N n)]
    exact (h.mono (StepsMDS.readout_block T D N e)).trans
      (StepsMDS.bound_final (mds_cauchy he) hw h hb hp hq N hn)

end OAI.NumberTheory.Langlands.Transverse
