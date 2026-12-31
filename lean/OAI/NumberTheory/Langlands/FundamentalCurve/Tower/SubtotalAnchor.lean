module

public import OAI.NumberTheory.Langlands.MotionEval.Anchor
public import OAI.NumberTheory.Langlands.Subtotal
import OAI.NumberTheory.Langlands.PlacePt.PointRational

/-! The subtotal is generated without normal closure. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

variable [HaveStabCompat] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {S : Finset Nat.Primes}

theorem subtotal_generated {H : Subgroup T.K} (hc : IsClosed (H : Set T.K))
    (h : ∀ p ∉ S, ∀ (ω : MotionEval T.K p) (x : T.K), (1,x) ∈ ω.stab → x ∈ H) :
    subtotal T.K S ≤ H := by
  refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr ?_) hc
  intro x hx
  obtain ⟨k,⟨p,hp,ω,hk⟩,c⟩ := Group.mem_conjugatesOfSet_iff.mp hx
  obtain ⟨g,rfl⟩ := isConj_iff.mp c
  let z : T.Z := (1,g)
  obtain ⟨ω',e⟩ := MotionEval.anchored
    ((ω.anchor.rational_smul z).trans ω.rational_anchor)
  apply h p hp ω'
  rw [ω.stab_anchor] at hk
  rw [ω'.stab_anchor, e]
  rw [show ((1, g*k*g⁻¹) : T.Z) = z * (1,k) * z⁻¹ from Prod.ext (by simp [z]) rfl]
  change _ • _ = _
  rw [mul_smul, inv_smul_smul, mul_smul, (ω.anchor.mem_D _).mp hk]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
