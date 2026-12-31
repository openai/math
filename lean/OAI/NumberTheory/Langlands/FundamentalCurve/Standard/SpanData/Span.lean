module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Stage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Unary.UnaryBasic

/-!
# Substitutions for the arrows in fc:span:arrows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Shadow TimeGroup

variable {G : Ground} {A : Arena G} {k W : Type} [Field k] {P : Pool W}
  {d : Model k P}
  {E : Nat.Primes → Type}

namespace SpanData

variable {F : Ground} {B : Arena F} (D : SpanData A d) (X : StageData E B d)
variable {S T : Retained}

/-- The scalar standard background embeds in the middle background. -/
structure Includes : Prop where
  ok {S x} : X.OK S x → D.OK S x
  tr {x} : X.sc.rat x → ∀ z, D.sc.tr z x = X.profile x z.1.toAdd

namespace Includes
variable {D X} (h : D.Includes X)

/-- Associate to a pose its time only. -/
def right (S) : (D.stage S).Subst (X.stage S) where
  index z := Kept.gen z.1.toAdd
  ident _ := .refl d
  bg := by
    intro w f g
    rw [X.bg] at g
    show D.Bg S w (fun z => f (Kept.gen z.1.toAdd))
    refine ⟨h.ok g.ok,g.mem,fun z => ?_⟩
    exact Eq.trans (g.reads (.gen z.1.toAdd) ()) (h.tr g.ok.rat z).symm

theorem right_read (p x) :
    D.read S ((h.right S).map p x) = d.move ((h.right S).wireMove p) (X.read S x) := rfl

theorem right_injective (p) : Function.Injective ((h.right S).map p) := by
  intro x y e
  apply X.injective S
  apply d.move_injective ((h.right S).wireMove p)
  rw [← right_read, ← right_read, e]

theorem right_square (i : S ⊆ T) (z : G.Z) :
    (D.motion i z).trans (h.right T) =
      (h.right S).trans ((X.delete i).trans (X.turn T z.1.toAdd)) := by
  refine subst_ext fun y => ?_
  let b (t) : Σ a, (X.scope.models T a).Identification d :=
    ⟨Kept.gen t,.refl _⟩
  exact congrArg b (add_comm z.1.toAdd y.1.toAdd)

end Includes

variable {D}
variable {M : Type} {Y : Stage (fun _ : M => d)} {pose : G.Z → M}
variable (u : Y.Unary D.sc pose)

/-- Lift to a full (all-place) unary stage by the same generic pose. -/
def left (S) : (D.stage S).Subst Y where
  index := pose
  ident _ := .refl d
  bg := by
    intro w f h
    obtain ⟨s,m,p⟩ := u.bg_iff.mp h
    exact (D.bg S _ _).mpr ⟨.of_strict s,m,p⟩

theorem left_read (p x) :
    D.read S ((left u S).map p x) =
      d.move ((left u S).wireMove p) (Y.read (pose 1) x) := rfl

theorem left_injective (p) : Function.Injective ((left u S).map p) := by
  intro x y e
  apply u.injective
  apply d.move_injective ((left u S).wireMove p)
  rw [← left_read, ← left_read, e]

theorem left_square (i : S ⊆ T) (z) (f : Y.Subst Y)
    (act : ∀ y, pose (z*y) = f.index (pose y))
    (refl : ∀ y, f.ident (pose y) = .refl d) :
    (D.motion i z).trans (left u T) = (left u S).trans f := by
  refine subst_ext fun y => Sigma.ext (act y) ?_
  change HEq ((Model.Identification.refl d).trans (.refl d))
    ((f.ident (pose y)).trans (.refl d))
  rw [refl]

end SpanData
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
