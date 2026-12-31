module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo.ProductBase
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Motion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.DownSES

/-! The equivariant short exact sequence. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo
open scoped CompactlySupported
attribute [local instance low] InnerProductSpace.complexToReal
open CategoryTheory Sites Forms HeckeLFunctions HeckeLFunctions.Lift

variable {k : Type} [Field k] [Points k]
  {G : Ground} [ContinuousConstSMul G.Z G.Pt]
  {D : Display k} {S : Deck D G.Z}
  {U : Setup D (Div G)} {H : Harmonic G.K}
  {l : U.Leaf H} {deg : Div G →ₗ[ℝ] ℝ}
  (s : Solo G S l deg)

include s

/-- Deck action on the setup. -/
def motion : U.Motion S where
  p := G.turn
  p_one x := by rw [G.turn_one]; rfl
  p_mul z w x := by rw [G.turn_mul]; rfl
  compare := s.compare

lemma plane_pull (z) {x} (h : x ∈ plane G H deg) : pull G H z x ∈ plane G H deg :=
  s.mem_domain.mp ((s.moves z).domain (s.mem_domain.mpr h))

variable [HaveOmega k] [IsSite D]

/-- Action on the lift extension. -/
def action : U.ext.Action S :=
  have := s.good
  s.motion.action

/-- Equivariance of the short exact sequence. -/
def equivariance : U.ext.seq.Action S where
  a := s.action.onA
  c := s.action.onC
  b := s.action.onB
  i := s.action.maps_i
  p := s.action.maps_π

lemma label_pull (z x X) :
    s.action.label.move z X (((s.includeB x).app _).val) =
      ((s.includeB (pull G H z x)).app X).val := by
  have := s.good
  rw [s.action.label_move, action, s.motion.action_comparison]
  exact Prod.ext (congrArg (Γₘ.eval X) ((s.moves z).tensor
    s.ready.choose_spec s.ready.choose_spec x.1)) rfl

theorem equivariant (z x) :
    s.equivariance.b.pull z (s.includeB x) = s.includeB (pull G H z x) :=
  Γₘ.ext fun X => Subtype.ext (s.label_pull z x X)

lemma d_pull (z) {x} (h : x ∈ plane G H deg) (X) :
    s.action.d.move z X ((l.emit x).app _) =
      (l.emit (pull G H z x)).app X := by
  change (s.motion.down _).move z X _ = _
  rw [s.motion.move_eq]
  exact congrArg (Γₘ.eval X) ((s.moves z).emit (s.mem_domain.mpr h))

theorem lift_equivariant (z x) :
    s.equivariance.c.pull z (s.planeLift x) =
      s.planeLift ⟨_, s.plane_pull z x.property⟩ :=
  Γₘ.ext fun X => Subtype.ext (Prod.ext (s.label_pull z x.val X) (s.d_pull z x.property X))

end OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo
