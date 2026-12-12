module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Tens

/-!
# Duals of mixed Hodge structures
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix DirectSum

lemma hodgeChar_zero (t) : hodgeChar 0 t = 1 := by simp [hodgeChar_apply]

lemma hodgeChar_neg (i t) : hodgeChar (-i) t = (hodgeChar i t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← hodgeChar_add, neg_add_cancel, hodgeChar_zero])

variable {n : Type} [DecidableEq n] [Fintype n]
variable {T : HT → GL n ℂ}

lemma mem_hodgeSpace_dual {i x} :
    x ∈ hodgeSpace (fun t => glDual (T t)) i ↔
      ∀ t y, x ⬝ᵥ ((T t).val *ᵥ y) = hodgeChar (-i) t * (x ⬝ᵥ y) := by
  rw [mem_hodgeSpace]
  apply forall_congr'
  intro t
  have hn : hodgeChar i t ≠ 0 := Units.isUnit (hodgeChar i |>.toHomUnits t) |>.ne_zero
  simp only [hodgeChar_neg, eq_inv_mul_iff_mul_eq₀ hn]

  rw [← (dotProductEquiv ℂ n).injective.eq_iff, LinearMap.ext_iff,
    (glLinear (T t)).surjective.forall]
  apply forall_congr'
  intro y
  change _ ⬝ᵥ ((T t).val *ᵥ y) = _ ⬝ᵥ ((T t).val *ᵥ y) ↔ _
  rw [dotProduct_glDual_mulVec, smul_dotProduct, smul_eq_mul, eq_comm]

lemma hodgeSpace_dual_le (i) :
    hodgeSpace (fun t => glDual (T t)) i ≤ dotPerp (part (hodgeSpace T) (· ≠ -i)) := by
  rw [le_dotPerp]
  refine part_le fun j hj y hy => mem_dotPerp.mpr fun x hx => ?_
  rw [dotProduct_comm]
  by_contra h
  apply hj
  refine hodgeChar_injective (MonoidHom.ext fun t => mul_right_cancel₀ h ?_)
  simpa only [mem_hodgeSpace.mp hy, dotProduct_smul, smul_eq_mul] using
    mem_hodgeSpace_dual.mp hx t y

namespace Exhausts

variable (h : Exhausts T)
include h

lemma dual_space (i) :
    hodgeSpace (fun t => glDual (T t)) i = dotPerp (part (hodgeSpace T) (· ≠ -i)) := by
  refine le_antisymm (hodgeSpace_dual_le i) (fun x hx => mem_hodgeSpace_dual.mpr fun t y => ?_)
  refine h.induction y ?_ (fun _ _ h₁ h₂ => by
    rw [mulVec_add, dotProduct_add, h₁, h₂, dotProduct_add, mul_add])
  intro j z hz
  rw [mem_hodgeSpace.mp hz, dotProduct_smul, smul_eq_mul]
  by_cases hj : j = -i
  · rw [hj]
  rw [mem_dotPerp.mp hx z (le_part _ j hj hz), mul_zero, mul_zero]


lemma dual_part (P : ℤ × ℤ → Prop) :
    part (hodgeSpace (fun t => glDual (T t))) P =
      dotPerp (part (hodgeSpace T) (fun j => ¬P (-j))) := by
  rw [part, iSup_subtype']
  simp only [h.dual_space]
  rw [← dotPerp_iInf, h.isInternal.part_iInf]
  congr 2
  funext j
  exact propext ⟨fun hf hp => hf ⟨-j,hp⟩ (neg_neg j).symm,
    fun hp k he => hp (neg_eq_iff_eq_neg.mpr he ▸ k.property)⟩

lemma dual : Exhausts (fun t => glDual (T t)) := by
  rw [Exhausts, ← part_true, h.dual_part]
  simp only [not_true_eq_false, part_false, dotPerp_bot]

end Exhausts


omit [DecidableEq n] in
lemma conjSub_dotPerp (S : Submodule ℂ (n → ℂ)) :
    conjSub (dotPerp S) = dotPerp (conjSub S) := by
  rw [conjSub_eq_twistSub, twistSub_dotPerp, conjSub_eq_twistSub]

namespace MHS

variable (M : MHS n)

/-- Dual of a mixed Hodge structure. -/
@[simps]
def dual : MHS n where
  W w := dotPerp (M.W (-1-w))
  F p := dotPerp (M.F (1-p))
  defined_W _ := (M.defined_W _).dotPerp
  opposed := by
    simp only [conjSub_dotPerp]
    exact M.opposed.dual.orderIso (Submodule.orderIsoMapComap (dotProductEquiv ℂ n)).symm

lemma dual_piece (i) :
    M.dual.piece i = dotPerp (part M.piece (· ≠ -i)) := by
  let e := (Submodule.orderIsoMapComap (dotProductEquiv ℂ n)).symm
  simp only [piece, dual, conjSub_dotPerp]
  have h := congrArg e (M.opposed.dual_piece i)
  rw [orderIso_delignePiece] at h
  exact h


lemma dual_action (t) : M.dual.action t = glDual (M.action t) := by
  refine M.dual.action_eq fun i x hx => ?_
  rw [M.dual_piece, ← M.hodgeSpace_eq, ← M.exhausts.dual_space] at hx
  exact mem_hodgeSpace.mp hx t

lemma dual_sys : M.dual.sys = M.sys.dual :=
  RSys.ext (map_one glDual).symm (funext M.dual_action)

lemma dual_dual : M.dual.dual = M :=
  action_injective (MonoidHom.ext fun _ => by rw [dual_action, dual_action, glDual_glDual])

end MHS

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*} {X : RSys K I n} {h : HT → I}

lemma HasMHS.dual {M} (hx : X.HasMHS h M) : X.dual.HasMHS h M.dual where
  act t := by rw [dual_T, hx.act, MHS.dual_action]
  defined p := by
    rw [MHS.dual_F, dRSub_dotPerp]
    exact (hx.defined _).dotPerp

lemma IsMHS.dual (hx : X.IsMHS h) : X.dual.IsMHS h :=
  hx.hasMHS.dual.isMHS

namespace Exhausts

variable (hx : X.Exhausts h)
include hx

lemma dual : X.dual.Exhausts h :=
  Groups.Exhausts.dual hx

lemma dual_hodgePiece (i) :
    X.dual.hodgePiece h i = dotPerp (part (X.hodgePiece h) (· ≠ -i)) :=
  hx.dual_space i

lemma dual_hodge_part (P : ℤ × ℤ → Prop) :
    part (X.dual.hodgePiece h) P = dotPerp (part (X.hodgePiece h) (fun j => ¬P (-j))) :=
  hx.dual_part P


lemma dual_W (w) : X.dual.W h w = dotPerp (X.W h (-1-w)) := by
  simp only [W_part, hx.dual_hodge_part, Prod.fst_neg, Prod.snd_neg]
  congr 2
  funext; exact propext (by omega)

lemma dual_F (p) : X.dual.F h p = dotPerp (X.F h (1-p)) := by
  simp only [F_part, hx.dual_hodge_part, Prod.fst_neg]
  congr 2
  funext; exact propext (by omega)

lemma dual_FdR (p) : X.dual.FdR h p = dotPerp (X.FdR h (1-p)) := by
  rw [FdR, hx.dual_F, dRSub_dotPerp]
  rfl

end Exhausts
end RSys
end OAI.NumberTheory.Transcendence.Groups
