module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.PolarizedVariation
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws
import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.NullDirections
import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Generality
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.IntegerWire
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RJordan

/-!
# Assignment of a pad to a Hodge flag (G.12)

Using the graded Maxwell invariance and frame alignment
we find the assignment is unambiguous. Also, it respects
reframing. In particular the field is equivariant.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.MumfordTate.H.VHS Pairing Matrix

variable {n : Type} [DecidableEq n] [Fintype n]

section

variable {B : Pairing n} {F : Filtration n} {q : n → ℤ} {S : Mat n}

lemma occurs (hf : IteratedPeriods.PolarizedFlagFrame B F q S) (i : ℤ) :
    Occurs F i ↔ ∃ j, q j = i := by
  constructor
  · contrapose!
    intro h
    have hn : F i = F (i+1) := by
      ext y
      obtain ⟨x,rfl⟩ := mat_surj hf.isUnit y
      simp only [hf.mem,OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.mem_standardFiltration]
      exact forall_congr' (fun j => imp_congr (by specialize h j; omega) Iff.rfl)
    exact not_ne_iff.mpr hn
  · rintro ⟨j,rfl⟩ h
    have h' := hf.mem.mpr (OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.single_mem_standardFiltration j le_rfl)
    rw [h] at h'
    simpa using (hf.mem.mp h') j (by omega)

lemma occurs_push {g : Mat n} (hg : IsUnit g) (i : ℤ) :
    Occurs (push g F) i ↔ Occurs F i :=
  (Submodule.map_injective_of_injective (f := Matrix.mulVecLin g)
    (Matrix.mulVec_injective_iff_isUnit.mpr hg)).ne_iff

-- Adaptation of OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.move allowing pairing to change
private lemma move_attire {C : Pairing n} {g : Mat n} (h : IteratedPeriods.PolarizedFlagFrame B F q S)
    (u : IsUnit g) (hg : star g * C.Q * g = B.Q) (h' : C.Positive (push g F)) :
    IteratedPeriods.PolarizedFlagFrame C (push g F) q (g * S) where
  isUnit := u.mul h.isUnit
  step i := by
    obtain ⟨p,T,j⟩ := OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.of_positive h'
    obtain ⟨k,e⟩ := (occurs j (q i)).mp ((occurs_push u _).mpr ((occurs h _).mpr ⟨i,rfl⟩))
    rw [← e]
    exact j.step k
  push := by rw [push_mul, h.push]
  diag := by
    rw [star_eq_conjTranspose] at hg
    rw [conjTranspose_mul, mul_assoc Sᴴ, mul_assoc Sᴴ, ← mul_assoc (_ * _), hg]
    exact (mul_assoc _ _ _).symm.trans h.diag

end

variable [Digit] {A : Arena} {t : Therm} [A.FlagInterpolation] [A.Fold] [StateLaws]

private lemma matched (f k : n → ComplexState A t Unit) (hf : ∀ i, (f i).Maxwell)
    {g : Mat n} (u : star g * g = 1) (h : ∀ i j, g i j ≠ 0 → k i = f j) :
    (StateSpace.cfamily f).wire g = StateSpace.cfamily k := by
  have d := vet_unitary u
  obtain ⟨σ,nz⟩ := perm_ne_zero (vet.mpr d)
  have a (j) := h (σ j) j (nz j)
  have dp : ((1 : Mat n).submatrix σ id).det ≠ 0 := by simp [det_permute]
  apply (StateSpace.isometry_wire dp).injective
  rw [← StateSpace.wire_mul dp d]
  refine Eq.trans ?_ (StateSpace.wire_perm σ.symm (StateSpace.cfamily k)).symm
  rw [StateSpace.creindex_cfamily, show
    (fun i => k (σ.symm.symm i)) = f from funext a]
  rw [← show g.submatrix σ id = (1 : Mat n).submatrix σ id * g by
    simpa using submatrix_mul (1 : Mat n) g σ id id Function.bijective_id]
  refine graded_wire f hf (g := g.submatrix σ id) ?_ (fun i j z => (a i).symm.trans (h (σ i) j z))
  rw [show star (g.submatrix σ id) = (star g).submatrix id σ from rfl, submatrix_mul_equiv, u]
  rfl

lemma assign_eq {B : Pairing n} {F : Filtration n} {W : ℤ → ComplexState A t Unit}
    (hw : ∀ i, Occurs F i → (W i).Maxwell) {q S} (hf : IteratedPeriods.PolarizedFlagFrame B F q S) :
    assign B W F = (StateSpace.cfamily (W ∘ q)).wire S := by
  obtain ⟨p,T,j,r⟩ : ∃ p T, IteratedPeriods.PolarizedFlagFrame B F p T ∧ assign B W F = (StateSpace.cfamily (W ∘ p)).wire T :=
    Classical.epsilon_spec
      (p := fun x => ∃ p T, IteratedPeriods.PolarizedFlagFrame B F p T ∧ x = (StateSpace.cfamily (W ∘ p)).wire T) ⟨_,q,S,hf,rfl⟩
  let s : GL n ℂ := hf.isUnit.unit
  let g := s⁻¹ * j.isUnit.unit
  have ⟨b,u⟩ := SchwarzBounds.alignment (g := s) (h := j.isUnit.unit) hf j
  have e : T = S * g.val := congrArg Units.val (mul_inv_cancel_left s j.isUnit.unit).symm
  rw [r, e, StateSpace.wire_mul (vet.mp hf.isUnit) (vet.mp g.isUnit)]
  exact congrArg _ (matched (W ∘ p) (W ∘ q)
    (fun i => hw _ ((occurs j _).mpr ⟨i,rfl⟩)) u
    (fun i k h => congrArg W (sub_eq_zero.mp (not_not.mp fun ne => h (b ne)))))

section
omit [Digit] [StateLaws]

private lemma twin_dbl (g : Matrix n n ℤ) : twin g = DigitWindows.dbl g⁻¹ᵀ := by
  ext ⟨i,b⟩ ⟨j,c⟩
  simp [twin,mixMatrix,one_apply,DigitWindows.dbl_apply]

lemma twin_rep {Γ : Type} [Group Γ] {ρ : Γ → Matrix n n ℤ} (hρ : IsIntegralRep ρ) :
    IsIntegralRep (fun d => twin (ρ d)) := by
  apply IsIntegralRep.mk'
  · rw [hρ.map_one,twin_dbl,inv_one,transpose_one,DigitWindows.dbl_one]
  · intro d e
    rw [hρ.map_mul,twin_dbl,twin_dbl,twin_dbl,Matrix.mul_inv_rev,transpose_mul,DigitWindows.dbl_mul]

end

lemma assignment : AssignmentAt (A := A) (t := t) (n := n) where
  context g hg x := by
    let u : GL n ℤ := ((Matrix.isUnit_iff_isUnit_det _).mpr hg).unit
    change _ = x.wire (u.val.map _)
    rw [twin_dbl, StateSpace.wire_eq_label, StateSpace.label, StateSpace.realify_contra, Matrix.coe_units_inv]
    rfl
  choice _ _ hw _ _ hf := assign_eq hw hf
  reframe h _ hw g hg hq h' := by
    obtain ⟨q,S,hf⟩ := OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.of_positive h
    rw [assign_eq hw hf, assign_eq (fun i hi => hw i ((occurs_push hg i).mp hi))
      (move_attire hf hg hq h'), StateSpace.wire_mul (vet.mp hg) (vet.mp hf.isUnit)]

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
