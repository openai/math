module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.Operations

/-!
# Rounding estimates on digital registers

Assembly interface (`[DigitScale.Facts]`) isolating our asymptotic estimates,
in order to decouple downstream users from the digit proofs.
-/

@[expose] public section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth MovingFlags Filter
open scoped Alphabet Matrix

variable {ι α β γ : Type}

namespace DigitScale

open Register
variable (M : DigitScale ι)

/-- SystemExistence of two varying along the ultrafilter. -/
def dy (n : ι → ℕ) : UltraGerm M.U ℂ :=
  seqGerm M.U (fun i => 2 ^ n i)

lemma dy_add (n m : ι → ℕ) : M.dy (n+m) = M.dy n * M.dy m :=
  Germ.coe_eq.mpr (.of_forall fun i => pow_add _ (n i) (m i))

@[simp] lemma dy_zero : M.dy 0 = 1 :=
  Germ.coe_eq.mpr (.of_forall fun _ => pow_zero _)

@[simp] lemma dy_ne_zero (n : ι → ℕ) : M.dy n ≠ 0 := by
  change seqGerm M.U _ ≠ seqGerm M.U (fun _ => 0)
  rw [Ne, Germ.coe_eq]
  intro h
  obtain ⟨i,hi⟩ := h.exists
  exact pow_ne_zero _ (by norm_num) hi

end DigitScale

namespace MovingFlags

variable {u : Ultrafilter ι}

/-- Complex conjugation on motes. -/
def germConj (u : Ultrafilter ι) : UltraGerm u ℂ →+* UltraGerm u ℂ :=
  germMap u (starRingEnd ℂ)

lemma germConj_mk (f : ι → ℂ) :
    germConj u (seqGerm u f) = seqGerm u (fun i => starRingEnd ℂ (f i)) := rfl

lemma germConj_int (x : UltraGerm u ℤ) :
    germConj u (glow u x) = glow u x := by
  induction x using Germ.inductionOn with
  | _ x =>
    change seqGerm u (fun i => starRingEnd ℂ (x i)) = seqGerm u (fun i => (x i : ℂ))
    simp

@[simp] lemma germConj_involutive (x : UltraGerm u ℂ) : germConj u (germConj u x) = x := by
  induction x using Germ.inductionOn with
  | _ x => exact Germ.coe_eq.mpr (.of_forall fun i => star_star (x i))

lemma LogScale.Good.germConj {r : LogScale u} {p} {x : UltraGerm u ℂ} (h : r.Good p x) :
    r.Good p (germConj u x) :=
  h.map (starRingEnd ℂ) fun _ => by simp

lemma LogScale.All.germConj {r : LogScale u} {p} {g : Matrix α β (UltraGerm u ℂ)} (h : r.All p g) :
    r.All p (g.map (germConj u)) :=
  fun i j => (h i j).germConj

lemma matrix_germConj (f : ι → Matrix α β ℂ) :
    matrixGerm u (fun i => (f i).map (starRingEnd ℂ)) =
      (matrixGerm u f).map (germConj u) := rfl

lemma map_germConj_involutive (g : Matrix α β (UltraGerm u ℂ)) :
    (g.map (germConj u)).map (germConj u) = g :=
  Matrix.ext fun _ _ => germConj_involutive _

lemma LogScale.TwoWay.germConj [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {r : LogScale u} {p} {g : Matrix α β (UltraGerm u ℂ)} {h : Matrix β α (UltraGerm u ℂ)}
    (e : r.TwoWay p g h) : r.TwoWay p (g.map (germConj u)) (h.map (germConj u)) :=
  ⟨e.toInversePair.map _, e.fwd.germConj, e.bwd.germConj⟩

end MovingFlags

namespace DigitScale

open Register
variable (M : DigitScale ι)

/-- On the indicated low input bits, the indicated high output bits are thin. -/
def BlockThin {n : ι → ℕ} (s t : ι → ℕ)
    (f : ∀ i, ComplexDigits (n i) β → ComplexDigits (n i) α) : Prop :=
  M.Thin (fun i (x : ComplexDigits (t i) β) =>
    ComplexDigits.cut (s i) (n i - s i) (f i (ComplexDigits.place 0 (n i) x)))

/-- Contract for asymptotic digital calculations. -/
class Facts : Prop where
  quasi_slice {ι α : Type} [Finite α] (M : DigitScale ι) (n : ι → ℕ)
      (s : α → ι → ℕ) (b : ι → ℕ) :
    M.QuasiAdditive (fun i (x : ComplexDigits (n i) α) => ComplexDigits.slice (fun j => s j i) (b i) x)
  quasi_injectAt {ι α : Type} [Finite α] (M : DigitScale ι) (n : ι → ℕ)
      (s : α → ι → ℕ) (b : ι → ℕ) :
    M.QuasiAdditive (fun i (x : ComplexDigits (n i) α) => ComplexDigits.injectAt (fun j => s j i) (b i) x)
  quasi_q {ι α β : Type} [Finite α] [Finite β] (M : DigitScale ι) (n : ι → ℕ)
      (g : Matrix β α (UltraGerm M.U ℂ)) :
    M.QuasiAdditive (q n g)
  q_add {ι α β : Type} [Finite α] [Finite β] (M : DigitScale ι) (n : ι → ℕ)
      (g h : Matrix β α (UltraGerm M.U ℂ)) :
    M.Near (q n (g + h)) (fun i x => q n g i x + q n h i x)
  q_germConj {ι α β : Type} [Finite α] [Finite β] (M : DigitScale ι) (n : ι → ℕ)
      (g : Matrix β α (UltraGerm M.U ℂ)) :
    M.Near
      (fun i x => q n (g.map (germConj M.U)) i (ComplexDigits.bar _ _ x))
      (fun i x => ComplexDigits.bar _ _ (q n g i x))
  blockThin_q {ι α β : Type} [Finite α] [Finite β] (M : DigitScale ι) (n : ι → ℕ)
      {s t : ι → ℕ} {g : Matrix β α (UltraGerm M.U ℂ)} :
    M.Small ((M.dy t / M.dy s) • g) → M.BlockThin s t (q n g)
  /-- For multiplication (wire composition hg; label composition qg after qh),
  control the two effects respectively: multiplication by g of rounding errors;
  wraps from applying h to low bits. -/
  blockThin_error {ι α β γ : Type} [Finite α] [Fintype β] [Finite γ] (M : DigitScale ι)
      {n s t : ι → ℕ} {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix γ β (UltraGerm M.U ℂ)} :
    M.Small ((M.dy s)⁻¹ • g) →
    M.Small ((M.dy t / M.dy n) • h) →
    M.BlockThin s t (fun i x => q n (h * g) i x - q n g i (q n h i x))

export Facts (quasi_slice quasi_injectAt quasi_q q_add q_germConj blockThin_q blockThin_error)

/-! ### Immediate consequences -/

lemma blockThin_zero_full {n : ι → ℕ} (f : ∀ i, ComplexDigits (n i) β → ComplexDigits (n i) α) :
    M.BlockThin 0 n f ↔ M.Thin f := by
  have h (i : ι) (x : ComplexDigits (n i) β) : ComplexDigits.place 0 (n i) x = x :=
    funext fun _ => Prod.ext (Bits.place_self _) (Bits.place_self _)
  have k (i : ι) (x : ComplexDigits (n i) α) : ComplexDigits.cut 0 (n i) x = x :=
    funext fun _ => Prod.ext (Bits.cut_self _) (Bits.cut_self _)
  change M.Thin (fun i x => ComplexDigits.cut 0 (n i) (f i (ComplexDigits.place 0 (n i) x))) ↔ _
  simp_rw [h, k]

variable [Facts] [Finite α]

lemma quasi_cut (n a m : ι → ℕ) (α : Type) [Finite α] :
    M.QuasiAdditive (fun i (x : ComplexDigits (n i) α) => ComplexDigits.cut (a i) (m i) x) :=
  M.quasi_slice n (fun _ => a) m

lemma quasi_place (n a m : ι → ℕ) (α : Type) [Finite α] :
    M.QuasiAdditive (fun i (x : ComplexDigits (n i) α) => ComplexDigits.place (a i) (m i) x) :=
  M.quasi_injectAt n (fun _ => a) m

lemma qiso_chart (n a b : ι → ℕ) (e : ∀ i, n i = a i + b i) (α : Type) [Finite α] :
    M.QuasiAdditiveEquiv (fun i => ComplexDigits.chart _ _ (e i) α) := by
  have lo : M.QuasiAdditive (fun i x => (ComplexDigits.chart _ _ (e i) α x).1) :=
    .of_additive fun i => (ComplexDigits.goodChart _ _ (e i) α).add
  exact lo.pair (M.quasi_cut n a b α)

section
variable [Finite β]

omit [Facts] in
lemma q_zero_near (n : ι → ℕ) :
    M.Near (q n (0 : Matrix β α (UltraGerm M.U ℂ))) (fun _ _ => 0) :=
  .of_eventually ((q_zero ..).mono fun _ h => congrFun h)

omit [Facts] in
lemma q_one_near [DecidableEq α] (n : ι → ℕ) :
    M.Near (q n (1 : Matrix α α (UltraGerm M.U ℂ))) (fun _ => id) :=
  .of_eventually ((q_one ..).mono fun _ h => congrFun h)

lemma q_neg (n : ι → ℕ) (g : Matrix β α (UltraGerm M.U ℂ)) :
    M.Near (q n (-g)) (fun i x => -q n g i x) := by
  have h := M.q_add n (-g) g
  rw [neg_add_cancel] at h
  have h := ((h.symm.trans (M.q_zero_near n)).sub (.refl (q n g)))
  simpa only [add_sub_cancel_right, zero_sub] using h

lemma q_sub (n : ι → ℕ) (g h : Matrix β α (UltraGerm M.U ℂ)) :
    M.Near (q n (g - h)) (fun i x => q n g i x - q n h i x) := by
  simp only [sub_eq_add_neg]
  exact (M.q_add ..).trans (.add (.refl _) (M.q_neg n h))

lemma q_near {n : ι → ℕ} {g h : Matrix β α (UltraGerm M.U ℂ)}
    (hd : M.Small (M.dy n • (g - h))) :
    M.Near (q n g) (q n h) := by
  apply (M.q_sub n g h).thin
  rw [← M.blockThin_zero_full]
  exact M.blockThin_q _ (by simpa only [dy_zero, div_one] using hd)

end

lemma q_mul (n : ι → ℕ) [Fintype β] [Finite γ]
    {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix γ β (UltraGerm M.U ℂ)}
    (hh : M.Small h) (hg : M.Small g) :
    M.Near (q n (h * g)) (fun i x => q n g i (q n h i x)) := by
  rw [Scale.Near, ← M.blockThin_zero_full]
  apply M.blockThin_error
  · simpa only [dy_zero, inv_one, one_smul]
  · simpa only [div_self (M.dy_ne_zero n), one_smul]

lemma slice_bar (n : ι → ℕ) (s : α → ι → ℕ) (b : ι → ℕ) :
    M.Near
      (fun i (x : ComplexDigits (n i) α) => ComplexDigits.bar _ _ (ComplexDigits.slice (fun j => s j i) (b i) x))
      (fun i (x : ComplexDigits (n i) α) => ComplexDigits.slice (fun j => s j i) (b i) (ComplexDigits.bar _ _ x)) := by
  apply Scale.Near.symm
  have h := ((M.quasi_slice n s b).map_neg (fun _ => id)).thin_sub.comp_left
    (fun i d => (fun j => (0, (d j).2) : ComplexDigits (b i) α))
  exact h.congr fun _ x => funext fun _ => Prod.ext (sub_self _).symm rfl

lemma place_bar (n a m : ι → ℕ) (α : Type) [Finite α] :
    M.Near
      (fun i (x : ComplexDigits (n i) α) => ComplexDigits.bar _ _ (ComplexDigits.place (a i) (m i) x))
      (fun i (x : ComplexDigits (n i) α) => ComplexDigits.place (a i) (m i) (ComplexDigits.bar _ _ x)) := by
  apply Scale.Near.symm
  have h := ((M.quasi_place n a m α).map_neg (fun _ => id)).thin_sub.comp_left
    (fun i d => (fun j => (0, (d j).2) : ComplexDigits (m i) α))
  exact h.congr fun _ x => funext fun _ => Prod.ext (sub_self _).symm rfl

end DigitScale

/-! ## Arrow calculus -/

namespace Register

open Growth.LimitState

variable [StateSpace.Facts] [DigitScale.Facts]
variable {M : DigitScale ι} {n : ι → ℕ}

variable [Finite α]

section
variable [Finite β]
variable {g h : Matrix β α (UltraGerm M.U ℂ)}
variable {x : Register M.toScaledFamily n α} {y : Register M.toScaledFamily n β}

lemma Arrow.add (a : Arrow g x y) (b : Arrow h x y) : Arrow (g + h) x y :=
  (a.map.add b.map).of_near (M.q_add ..).symm

lemma Arrow.neg (a : Arrow g x y) : Arrow (-g) x y :=
  a.map.neg.of_near (M.q_neg ..).symm

lemma Arrow.sub (a : Arrow g x y) (b : Arrow h x y) : Arrow (g - h) x y :=
  (a.map.sub b.map).of_near (M.q_sub ..).symm

@[simp] lemma arrow_neg_iff : Arrow (-g) x y ↔ Arrow g x y :=
  ⟨fun a => neg_neg g ▸ a.neg, fun a => a.neg⟩

lemma Arrow.conj (a : Arrow g x y) :
    Arrow (g.map (germConj M.U)) (conj x) (conj y) := by
  apply (map_from_relabel (.addEquiv _)).mpr
  exact ((map_conj x).comp a.map).of_near (M.q_germConj ..).symm

lemma arrow_conj_iff :
    Arrow (g.map (germConj M.U)) (conj x) (conj y) ↔ Arrow g x y :=
  ⟨fun a => by simpa only [conj_conj, map_germConj_involutive] using a.conj, Arrow.conj⟩

lemma arrow_of_bounds (g : Matrix β α (UltraGerm M.U ℂ)) {t : ℝ}
    (hx : x ≤ anchor _ _ t) (hy : anchor _ _ t ≤ y) :
    Arrow g x y :=
  map_of_bounds (M.quasi_q ..) hy hx

lemma arrow_anchor (M : DigitScale ι) (n : ι → ℕ) (g : Matrix β α (UltraGerm M.U ℂ)) (t : ℝ) :
    Arrow (B := M.toScaledFamily) (n := n) g (anchor _ _ t) (anchor _ _ t) :=
  arrow_of_bounds _ le_rfl le_rfl

end

lemma Arrow.mul [Fintype β] [Finite γ]
    {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix γ β (UltraGerm M.U ℂ)}
    {x : Register M.toScaledFamily n α} {y : Register M.toScaledFamily n β} {z : Register M.toScaledFamily n γ}
    (b : Arrow h y z) (a : Arrow g x y)
    (hh : M.Small h) (hg : M.Small g) : Arrow (h * g) x z :=
  (a.map.comp b.map).of_near (M.q_mul n hh hg).symm

lemma maxwell_anchor (M : DigitScale ι) (n : ι → ℕ) (α : Type) [Finite α] (t : ℝ) :
    Maxwell (n := n) (α := α) M (anchor _ _ t) :=
  fun _ _ _ => arrow_anchor ..

lemma Maxwell.conj {x : Register M.toScaledFamily n α} (h : Maxwell M x) :
    Maxwell M (conj x) := by
  intro z hz d
  have a := (h _ hz.germConj).conj
  rw [Matrix.map_smulₛₗ _ (germConj M.U) _ (fun _ => _root_.map_mul _ _ _),
    Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _), germConj_involutive] at a
  exact a

@[simp] lemma maxwell_conj_iff {x : Register M.toScaledFamily n α} :
    Maxwell M (conj x) ↔ Maxwell M x :=
  ⟨fun h => conj_conj x ▸ h.conj, Maxwell.conj⟩

end Register

end OAI.NumberTheory.Transcendence.Schanuel
