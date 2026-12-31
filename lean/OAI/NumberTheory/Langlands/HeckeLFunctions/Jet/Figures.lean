module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Device
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Split
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.TollSize
public import OAI.NumberTheory.Langlands.ED.ProductDefs

/-!
# Evaluation shapes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open ED Scope
variable {C : Ac.{0}} [Tensor C] {S : Scope C} {H K X Y : C}
  {k : Type} [Field k] [Algebra K0 k] {k₀ : Scalars C k}
  {B : Type} [CommRing B] [Algebra k B]
  (L : S.sys.Loader S.sys H) (M : S.sys.Loader S.sys K)
  [Division] {d : ℕ} {ι : Type} [Fintype ι]

/-- A unary source tape mapping into the loaded frame-action diagram,
that won't be disturbed by the other jet. -/
structure StillEval (q : Key k₀ B S X) (p : Framed k ι B)
    (A : Diagram ι C) (D : Set (Width ι)) where
  ev : ∀ W, S.A (A W) (H ⊗ₒ X)
  natural : ∀ ⦃W W'⦄, W ∈ D → W' ∈ D → ∀ f : Division.Arrow W W',
    S.i.map (A.map f) ≫ₐ ev W' = ev W ≫ₐ L.arr (q.op (p.eval f))
  still (b) : L.Still M (q.op b)
  passive (W) : W ∈ D → M.cut (beam (ev W)) = S.sys.ten.lcyl K (beam (ev W))

/-- A moving image (the evaluation cut at each mixed width). -/
abbrev Shape (S : Scope C) (H X : C) (ι : Type) :=
  Width ι → S.Cut (H ⊗ₒ X)

def Shines (q : Key k₀ B S X) (p : Framed k ι B) (w : Shape S H X ι) : Prop :=
  ∀ ⦃U V⦄ (f : Division.Arrow U V), w U ≤ S.pull (L.arr (q.op (p.eval f))) (w V)

namespace StillEval
variable {L M} {q : Key k₀ B S X} {p : Framed k (Stamp d) B}
    {A : Diagram (Stamp d) C} {D : Set (Width (Stamp d))}
    (a : StillEval L M q p A D)

def West (w : Shape S H (X ⊗ₒ Y) (Spread d)) : Prop :=
  ∀ W ∈ D, ∀ V : Width (Stamp d), w (W.sum V) = S.sys.ten.cyl12 Y (beam (a.ev W))

def East (e : Shape S H (Y ⊗ₒ X) (Spread d)) : Prop :=
  ∀ V ∈ D, ∀ W : Width (Stamp d), e (W.sum V) = transverse Y (beam (a.ev V))

def loss (n : ℕ) := dark (a.ev (tollSize d n))

end StillEval

def overlap (w : Shape S H X ι) (e : Shape S K X ι) (W : Width ι) : ℝ :=
  rk (pane L M (w W) (e W))

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
