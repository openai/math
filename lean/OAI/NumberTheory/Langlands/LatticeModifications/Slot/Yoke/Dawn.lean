module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Yoke
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagFlat
import OAI.NumberTheory.Langlands.WireSys.Spec.SpecLocus

/-!
# Sharp probes in the tower
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot


open scoped Ac

open FundamentalCurve

namespace Yoke

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {J : Type} [Finite J] {i y : J} (h : Yoke i y)
variable [HaveDiagFlat] [B.Valid] [T.Valid] [SecondCountableTopology T.K] [T.ProductLaws]
variable {X : B.R.N}

include h

theorem probe (H : Subgroup T.K) (x : (T.prod J).pred X)
    (hx : ∀ g ∈ H, T.actAt y (1,g) x = x) (ε : ℝ) (he : 0 < ε) :
    ∃ Q, 0 < T.unary.mass Q ∧
      ∃ (Z : B.R.N) (r : Mor (X ⊗ₒ Q) Z) (a b : T.unary.pred Z),
        (T.atLevel H).mem b ∧
        (∀ z w, rk (a ⊔ T.D.action.act z b) = rk (a ⊔ T.D.action.act w b)) ∧
        ∀ z, dist (T.unary.ten.cyl Q ((h.tie T z).sp x))
          (T.unary.pre r (a ⊔ T.D.action.act z b)) ≤ ε * T.unary.mass Q := by
  obtain ⟨ls, hls⟩ := T.diagLadders y H
  obtain ⟨n, hn⟩ := (hls x hx ε he).exists
  let l := ls n
  let m := l.merge x
  obtain ⟨a, ha⟩ := h.at_i T m.left_mem
  obtain ⟨b, hb⟩ := m.right_mem
  refine ⟨l.Q, by rw [(T.axis i).mass_eq]; exact l.pos, m.Y, m.f, a, b, ?_, ?_⟩
  · rw [T.mem_atLevel]
    intro g hg
    apply (T.axis y).injective
    rw [← T.actAt_axis, hb]
    change T.actAt y _ ((T.prod J).ten.lcyl X l.K) = _
    rw [WireSys.Emb.app_lcyl, l.invariance hg]
    rfl
  have flat (z) : m.Flat (fun x => T.residue y i z x) :=
    (l.flat x).2 i h.ne z
  have joined (z) : T.axis i (a ⊔ T.D.action.act z b) =
      T.residue y i z m.left ⊔ T.residue y i z m.right := by
    rw [(T.axis i).app_sup, ← h.tie_i z a, ← h.tie_y z b, axis_tie, axis_tie, ha, hb]
  constructor
  · have eq (z) : (h.tie T z).sp (m.left ⊔ m.right) = a ⊔ T.D.action.act z b := by
      apply (T.axis i).injective
      rw [axis_tie, joined, (flat z).joint]
    intro z w
    rw [← eq, ← eq, WireSys.Spec.rk_sp, WireSys.Spec.rk_sp]
  intro z
  have eq : (h.tie T z).sp m.out = T.unary.pre m.f (a ⊔ T.D.action.act z b) := by
    apply (T.axis i).injective
    rw [axis_tie, (flat z).final, (T.axis i).app_pre, joined]
  rw [← eq, ← WireSys.Spec.sp_cyl, (T.axis i).mass_eq]
  exact ((h.tie T z).dist_sp_le ..).trans hn

end Yoke
end OAI.NumberTheory.Langlands.LatticeModifications.Slot
