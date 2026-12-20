module

public import OAI.NumberTheory.RankCircuits.World
public import OAI.NumberTheory.RankCircuits.Over
import OAI.LinearAlgebra.TensorProduct.Induction

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Module
open scoped Pointwise
open scoped NumberField TensorProduct

variable {S : Scene} {p : Nat.Primes} {K α ι : Type} [Field K]

namespace W

variable {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]

/-- Evaluation by a given color and ghost. -/
def branchEval (v : FinEmb K p) (j : ℤ) :
    Over K (W p A) →+* A :=
  Over.lift (ghost j)
    ((algebraMap (Cp p) A).comp (v.comp (algebraMap (𝓞 K) K)))

@[simp] lemma branchEval_tmul (v : FinEmb K p) (j : ℤ) (x : W p A) (y : 𝓞 K) :
    branchEval v j (x ⊗ₜ y) =
      ghost j x * algebraMap (Cp p) A (v (y : K)) := by
  simp [branchEval]

/-- Branch ideal. -/
@[expose] def branch (v : FinEmb K p) (j : ℤ) : Ideal (Over K (W p A)) :=
  RingHom.ker (branchEval v j)

lemma mem_branch (v : FinEmb K p) (j : ℤ) (x : Over K (W p A)) :
    x ∈ branch v j ↔ branchEval v j x = 0 := Iff.rfl

end W


namespace Spectrum

namespace Model

variable (M : Model S (Cp p))

def oe (F : Frame S) (U : Set F.M) :
    Over K (W p M.A) →+ Over K (W p M.A) :=
  Over.lmap (M.wact.e F U).toAddMonoidHom

lemma coord_oe (b : Basis ι ℤ (𝓞 K)) (i : ι) (F : Frame S) (U : Set F.M)
    (x : Over K (W p M.A)) :
    Over.coord b i (M.oe F U x) = M.wact.e F U (Over.coord b i x) := by simp [oe]

lemma branchEval_oe (v : FinEmb K p) (F : Frame S) {U : Set F.M}
    (h : IsCell U) (x : Over K (W p M.A)) :
    W.branchEval v 0 (M.oe F U x) = M.act.e F U (W.branchEval v 0 x) := by
  induction x using TensorProduct.inductionWithZero with
  | tmul x y =>
    simp only [oe, Over.lmap_tmul, LinearMap.toAddMonoidHom_coe, W.branchEval_tmul,
      ghost_e M F h]
    rw [zpow_zero, one_smul,mul_comm (W.ghost 0 x), mul_comm _ (algebraMap _ _ _),
      ← Algebra.smul_def,← Algebra.smul_def,map_smul]
  | _ => simp_all

end Model


namespace World

variable [NumberField K] (w : World S p α)

def overVal : (α → Over K (Ainf p)) →+* Over K (W p w.M.A) :=
  (Over.map w.x.wval.toRingHom).comp (Over.pi _ _ _).symm.toRingHom

lemma coord_overVal (b : Basis ι ℤ (𝓞 K)) (i : ι) (f : α → Over K (Ainf p)) :
    Over.coord b i (w.overVal f) = w.x.wval (fun a => Over.coord b i (f a)) := by
  simp [overVal]

lemma branchEval_overVal (v : FinEmb K p) (j : ℤ) (f : α → Over K (Ainf p)) :
    W.branchEval v j (w.overVal f) = w.x.val (fun a => W.branchEval v j (f a)) := by
  obtain ⟨z,rfl⟩ := (Over.pi _ _ _).surjective f
  simp [overVal,Over.pi_apply]
  induction z using TensorProduct.inductionWithZero with
  | zero => simp; exact (map_zero _).symm
  | add _ _ hx hy =>
    simp [hx,hy]
    rw [← map_add]
    rfl
  | tmul x y =>
    simp [Model.Symbol.ghost_wval]

    rw [← w.x.val.commutes,← map_mul]
    rfl

def signal : (α → 𝓞 K) →+* Over K (W p w.M.A) :=
  w.overVal.comp (RingHom.pi fun a => (Over.ofR _).comp (Pi.evalRingHom _ a))

lemma coord_signal (b : Basis ι ℤ (𝓞 K)) (i : ι) (f : α → 𝓞 K) :
    Over.coord b i (w.signal f) = w.x.wval (fun a => (b.repr (f a) i : Ainf p)) := by
  simp [signal,coord_overVal]

lemma branchEval_signal (v : FinEmb K p) (j : ℤ) (f : α → 𝓞 K) :
    W.branchEval v j (w.signal f) = w.x.val (fun a => v (f a)) := by
  simp [signal,branchEval_overVal,Over.ofR_apply]

/-- Tag of order n on a particular cell. Demand on subcells/bands where indicated. -/
@[expose] def Tag (F : Frame S) (U : Set F.M) (v : FinEmb K p) (n : ℕ)
    (f : α → 𝓞 K) : Prop :=
  w.M.oe F U (w.signal f) ∈ (W.branch v 0) ^ n

lemma tag_one (F : Frame S) {U : Set F.M} (h : IsCell U) (v : FinEmb K p) (f : α → 𝓞 K) :
    w.Tag F U v 1 f ↔ w.M.act.e F U (w.x.val (fun a => v (f a))) = 0 := by
  rw [Tag,pow_one (W.branch (A := w.M.A) v 0),W.mem_branch, w.M.branchEval_oe v F h,branchEval_signal]

end World

end Spectrum
end OAI.NumberTheory.RankCircuits
