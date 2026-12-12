module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.MovingCoordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.UltraproductFlags
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FamilyCompatibility

/-!
# GL on FullBand via matrices of germs

 Wrapper over FullBand.Label; compare prior Mantle
(using the finite band model, hence a wire other than the present StateSpace).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

open FullBand

variable {Ω I J : Type} [Digit] [FullBand.Core] [StateSpace.ComplexFacts]
  {B : Batch Ω} [B.VanishingBatch] {t : Therm} [Fintype I] [DecidableEq I]

open Classical in
def actByGerm (g : Matrix I I (UltraGerm B.U ℂ)) : ComplexBand B t I ≃o ComplexBand B t I :=
  if hg : IsUnit g then
    wireIso (isUnit_flicker.mp (((matrixGerm_surjective B.U g).choose_spec.symm) ▸ hg))
  else .refl _

/-- Scalar action. -/
def pin (z : UltraGerm B.U ℂ) : ComplexBand B t I ≃o ComplexBand B t I := actByGerm (z • 1)

lemma jack_flicker {g : Ω → Matrix I I ℂ} (hg : IsUnit (matrixGerm B.U g)) (x : ComplexBand B t I) :
    actByGerm (matrixGerm B.U g) x = x.wire g := by
  rw [actByGerm, dite_eq_left hg]
  exact wire_congr (isUnit_flicker.mp hg) (matrixGerm_eq.mp (matrixGerm_surjective B.U _).choose_spec) x

variable {g h : Matrix I I (UltraGerm B.U ℂ)}

@[simp] lemma jack_one (x : ComplexBand B t I) : actByGerm 1 x = x := by
  rw [← matrixGerm_one, jack_flicker (by rw [matrixGerm_one]; exact isUnit_one)]
  exact wire_one x

lemma jack_mul (hg : IsUnit g) (hh : IsUnit h) (x : ComplexBand B t I) :
    actByGerm (g * h) x = actByGerm g (actByGerm h x) := by
  obtain ⟨g, rfl⟩ := matrixGerm_surjective B.U g
  obtain ⟨h, rfl⟩ := matrixGerm_surjective B.U h
  rw [jack_flicker hg,jack_flicker hh,← matrixGerm_mul,
    jack_flicker (by rw [matrixGerm_mul]; exact hg.mul hh)]
  exact wire_mul (isUnit_flicker.mp hg) (isUnit_flicker.mp hh) x

lemma jackL (hg : IsUnit g) (x : ComplexBand B t I) : actByGerm g⁻¹ (actByGerm g x) = x := by
  rw [← jack_mul (isUnit_iff_exists_inv.mpr ⟨_,matL hg⟩) hg, matL hg, jack_one]

lemma jackR (hg : IsUnit g) (x : ComplexBand B t I) : actByGerm g (actByGerm g⁻¹ x) = x := by
  rw [← jack_mul hg (isUnit_iff_exists_inv.mpr ⟨_,matL hg⟩), matR hg, jack_one]

lemma D_jack (hg : IsUnit g) (x y : ComplexBand B t I) :
    (actByGerm g x).D (actByGerm g y) = x.D y := by
  obtain ⟨g,rfl⟩ := matrixGerm_surjective B.U g
  rw [jack_flicker hg, jack_flicker hg,D_wire (isUnit_flicker.mp hg)]

lemma sq_jack (hg : IsUnit g) (x y : ComplexBand B t I) :
    (actByGerm g x).sq (actByGerm g y) = x.sq y := by
  obtain ⟨g,rfl⟩ := matrixGerm_surjective B.U g
  rw [jack_flicker hg, jack_flicker hg,sq_wire (isUnit_flicker.mp hg)]

variable {z w : UltraGerm B.U ℂ}

omit [Digit] [FullBand.Core] [StateSpace.ComplexFacts] in
lemma mat_smul_unit {F : Type*} [Field F] {z : F} (hz : z ≠ 0) {g : Matrix I I F}
    (hg : IsUnit g) : IsUnit (z • g) :=
  hg.smul (isUnit_iff_ne_zero.mpr hz).unit

lemma jack_smul (hz : z ≠ 0) (hg : IsUnit g) (x : ComplexBand B t I) :
    actByGerm (z • g) x = pin z (actByGerm g x) := by
  rw [pin,← jack_mul (mat_smul_unit hz isUnit_one) hg,smul_mul_assoc,one_mul]

lemma jack_pin (hg : IsUnit g) (hz : z ≠ 0) (x : ComplexBand B t I) :
    actByGerm g (pin z x) = pin z (actByGerm g x) := by
  rw [← jack_smul hz hg,pin,← jack_mul hg (mat_smul_unit hz isUnit_one),
    mul_smul_comm, mul_one]

lemma pin_fleck {z : Ω → ℂ} (hz : seqGerm B.U z ≠ 0) (x : ComplexBand B t I) :
    pin (seqGerm B.U z) x = x.wire (fun ω => z ω • 1) := by
  rw [pin,← matrixGerm_one,← matrixGerm_smul,jack_flicker]
  rw [matrixGerm_smul,matrixGerm_one]
  exact mat_smul_unit hz isUnit_one

@[simp] lemma pin_one (x : ComplexBand B t I) : pin 1 x = x := by simp [pin]

lemma pin_mul (hz : z ≠ 0) (hw : w ≠ 0) (x : ComplexBand B t I) :
    pin (z*w) x = pin z (pin w x) := by
  change actByGerm _ x = pin z (actByGerm _ x)
  rw [← jack_smul hz (mat_smul_unit hw isUnit_one),smul_smul]

lemma pinL (hz : z ≠ 0) (x : ComplexBand B t I) : pin z⁻¹ (pin z x) = x := by
  rw [← pin_mul (inv_ne_zero hz) hz, inv_mul_cancel₀ hz, pin_one]

lemma pinR (hz : z ≠ 0) (x : ComplexBand B t I) : pin z (pin z⁻¹ x) = x := by
  rw [← pin_mul hz (inv_ne_zero hz), mul_inv_cancel₀ hz, pin_one]

omit [Digit] [FullBand.Core] [StateSpace.ComplexFacts] [Fintype I] [DecidableEq I] in
lemma flicker_fromBlocks {u : Ultrafilter Ω} {K L : Type}
    {R : Type*} (a : Ω → Matrix I K R) (b : Ω → Matrix I L R)
    (c : Ω → Matrix J K R) (d : Ω → Matrix J L R) :
    matrixGerm u (fun ω => fromBlocks (a ω) (b ω) (c ω) (d ω)) =
      fromBlocks (matrixGerm u a) (matrixGerm u b) (matrixGerm u c) (matrixGerm u d) := by
  ext (_|_) (_|_) <;> rfl

variable [Fintype J] [DecidableEq J]

lemma jack_ctensor {h : Matrix J J (UltraGerm B.U ℂ)}
    (hg : IsUnit g) (hh : IsUnit h) (x : ComplexBand B t I) (y : ComplexBand B t J) :
    actByGerm (fromBlocks g 0 0 h) (x.ctensor y) = (actByGerm g x).ctensor (actByGerm h y) := by
  obtain ⟨g,rfl⟩ := matrixGerm_surjective B.U g
  obtain ⟨h,rfl⟩ := matrixGerm_surjective B.U h
  rw [jack_flicker hg,jack_flicker hh,← wire_ctensor (isUnit_flicker.mp hg) (isUnit_flicker.mp hh),
    ← jack_flicker,flicker_fromBlocks,matrixGerm_zero,matrixGerm_zero]
  rw [flicker_fromBlocks,matrixGerm_zero,matrixGerm_zero]
  exact isUnit_fromBlocks_zero₂₁.mpr ⟨hg,hh⟩

lemma jack_creindex (hg : IsUnit g) (e : I ≃ J) (x : ComplexBand B t I) :
    actByGerm (Matrix.reindex e e g) (x.creindex e) = (actByGerm g x).creindex e := by
  obtain ⟨g,rfl⟩ := matrixGerm_surjective B.U g
  rw [jack_flicker hg, ← wire_creindex (isUnit_flicker.mp hg),← jack_flicker]
  · rfl
  · exact hg.map (Matrix.reindexAlgEquiv (UltraGerm B.U ℂ) (UltraGerm B.U ℂ) e)

lemma pin_ctensor (hz : z ≠ 0) (x : ComplexBand B t I) (y : ComplexBand B t J) :
    pin z (x.ctensor y) = (pin z x).ctensor (pin z y) := by
  unfold pin
  rw [← jack_ctensor (mat_smul_unit hz isUnit_one) (mat_smul_unit hz isUnit_one)]
  congr 2
  ext (_|_) (_|_) <;> simp [one_apply]

lemma jack_diagonal_cfamily (x : I → ComplexBand B t Unit)
    {z : I → UltraGerm B.U ℂ} (hz : ∀ i, z i ≠ 0) :
    actByGerm (diagonal z) (cfamily x) = cfamily (fun i => pin (z i) (x i)) := by
  obtain ⟨z,rfl⟩ := fuseVec_surjective B.U z
  have h : ∀ᶠ ω in B.U, ∀ i, z ω i ≠ 0 :=
    eventually_all.mpr fun i => Ultrafilter.eventually_not.mpr fun e => hz i (Germ.coe_eq.mpr e)
  rw [← flicker_diagonal, jack_flicker, wire_diagonal_cfamily x h]
  · exact congrArg _ (funext fun i => (pin_fleck (hz i) (x i)).symm)
  · rw [flicker_diagonal]
    simp [isUnit_iff_isUnit_det, Finset.prod_eq_zero_iff, hz]

lemma pin_cfamily (x : I → ComplexBand B t Unit) (hz : z ≠ 0) :
    pin z (cfamily x) = cfamily (fun i => pin z (x i)) := by
  rw [pin,show z • (1 : Matrix I I _) = diagonal (fun _ => z) by
    ext; simp [one_apply, diagonal_apply]]
  exact jack_diagonal_cfamily x (fun _ => hz)

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
