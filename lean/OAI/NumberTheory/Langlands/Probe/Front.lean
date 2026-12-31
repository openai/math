module

public import OAI.NumberTheory.Langlands.Probe.Model
public import OAI.NumberTheory.Langlands.Price.LiftDef
public import OAI.NumberTheory.Langlands.Price.Product.ProductDef
public import OAI.NumberTheory.Langlands.Price.PolyDef
public import OAI.NumberTheory.Langlands.ScaleDef
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.DG.Underlying

/-!
# Framing a probe operation

For P4 complementary frames, including the independent right factors
in Width. Applies to the `Priced` axioms without reference to presentation.

Fix parameters (`Dial`), including a positive scale and rotation, and
a probe (`Card`, bundled exact evaluations with `Priced`).
`Card.run` is the framed probe price with coefficient price given as
input. It depends also on frame parameter in the upper half-plane.
`Card.lin` is the action on charges; it allows all complex frame values.
See also `Net` (iteration).

Properties via `FrontAPI` (in namespace Probe). In particular:
* base value (at I);
* continuity;
* charge formula, affine, conjugation, contraction;
* naturality for transformations and products;
* interchange of two frames.

Charges are represented by functions on objects to ℂ, and
additivity by `IsCharge`.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open Price DG CategoryTheory
open scoped ComplexConjugate

structure Dial where
  ι : Type
  [fin : Fintype ι]
  d : ι → ℕ
  z : ι → ℂ
  mem : z ∈ upper
  k : ℝ := 1
  pos : 0 < k := by positivity
  rot : ℝ := 0

attribute [instance] Dial.fin

abbrev Dial.Grid (L : Dial) := L.ι → ℚ

abbrev Val (C : DGCat.{0}) [Stable C] := Com C.triCat


structure Card (L : Dial) (C D : DGCat.{0}) [Stable C] [Stable D] where
  eval : L.Grid → (D.triCat ⥤ C.triCat)
  priced : Priced L.d eval
  exact : ∀ x, TriCat.Exact (eval x)

section
variable {L M : Dial} {C D A B : DGCat.{0}} [Stable C] [Stable D] [Stable A] [Stable B]

@[expose] def Enhances (g : D.triCat ⥤ B.triCat) : Prop :=
  ∃ G : Enh D B, Nonempty (G.h ≅ g)

/-- Compatible evaluations in a square. -/
@[expose] def Card.Square (t : Card L C D) (u : Card L A B)
    (f : C.triCat ⥤ A.triCat) (g : D.triCat ⥤ B.triCat) : Prop :=
  ∀ x X, Nonempty ((u.eval x).obj (g.obj X) ≅ f.obj ((t.eval x).obj X))

@[expose] def Card.Swap (t : Card L C D) (u : Card M D B)
    (t' : Card L A B) (u' : Card M C A) : Prop :=
  ∀ x y X, Nonempty ((t.eval x).obj ((u.eval y).obj X) ≅
    (u'.eval y).obj ((t'.eval x).obj X))

end

structure Framing (C D : DGCat.{0}) [Stable C] [Stable D] where
  run : Val C → ℂ → Val D
  lin : ℂ → (C.triCat → ℂ) →ₗ[ℂ] (D.triCat → ℂ)

section
variable {L : Dial} {C D : DGCat.{0}} [Stable C] [Stable D]

structure Card.Spec (t : Card L C D) (F : Framing C D) : Prop where
  base (P) : (F.run P Complex.I).1 = (t.priced.price P L.z).scale L.k L.rot
  cont : ContinuousOn (fun x : Val C × ℂ => F.run x.1 x.2) (Prod.snd ⁻¹' uhp)
  charge (P) {w} : w ∈ uhp → (F.run P w).1.Z = F.lin w P.1.Z
  isCharge {W} : IsCharge W → ∀ w, IsCharge (F.lin w W)
  affine (w W X) : F.lin w W X = F.lin 0 W X + w * (F.lin 1 W X - F.lin 0 W X)
  bar (w W X) : F.lin (conj w) (fun Y => conj (W Y)) X = conj (F.lin w W X)
  contract (P) {W k w} : IsCharge W → 0 ≤ k → (∀ X, ‖W X‖ ≤ k * P.1.mass X) →
    w ∈ uhp → ∀ X, ‖F.lin w W X‖ ≤ k * (F.run P w).1.mass X

end
section

/-- A global choice of framings. -/
structure Kit where
  get : ∀ {L : Dial} {C D : DGCat.{0}} [Stable C] [Stable D],
    Card L C D → Framing C D

structure Kit.Law (F : Kit) : Prop where
  spec {L C D} [Stable C] [Stable D] (t : Card L C D) : t.Spec (F.get t)
  swap {L M C D A B} [Stable C] [Stable D] [Stable A] [Stable B]
    {t : Card L C D} {u : Card M D B} {t' : Card L A B} {u' : Card M C A} :
    t.Swap u t' u' → ∀ P, ∀ {w z}, w ∈ uhp → z ∈ uhp →
    (F.get u).run ((F.get t).run P w) z = (F.get t').run ((F.get u').run P z) w
  swapLin {L M C D A B} [Stable C] [Stable D] [Stable A] [Stable B]
    {t : Card L C D} {u : Card M D B} {t' : Card L A B} {u' : Card M C A} :
    t.Swap u t' u' → ∀ {W}, IsCharge W → ∀ w z,
    (F.get u).lin z ((F.get t).lin w W) = (F.get t').lin w ((F.get u').lin z W)
  natural {L C D A B} [Stable C] [Stable D] [Stable A] [Stable B]
    {t : Card L C D} {u : Card L A B} {f g} :
    t.Square u f g → ∀ {W}, IsCharge W → ∀ w,
    (F.get t).lin w (W ∘ f.obj) = ((F.get u).lin w W) ∘ g.obj
  display {L C D A B} [Stable C] [Stable D] [Stable A] [Stable B]
    {t : Card L C D} {u : Card L A B} {f g} {P : Val C} {Q : Val A} {w} :
    t.Square u f g → Enhances g →
    P.1.Display Q.1 f → w ∈ uhp → ((F.get t).run P w).1.Display ((F.get u).run Q w).1 g
  product {L C D A B} [Stable C] [Stable D] [Stable A] [Stable B] {E : TriCat.{0}}
    {t : Card L C D} {u : Card L A B} {f : C.triCat ⥤ E ⥤ A.triCat}
    {g : D.triCat ⥤ E ⥤ B.triCat} {P : Val C} {Q : Val A} {R : Price E} {w} :
    (∀ Y, t.Square u (f.flip.obj Y) (g.flip.obj Y)) →
    (∀ Y, Enhances (g.flip.obj Y)) → (∀ X, TriCat.Exact (g.obj X)) →
    P.1.Product R Q.1 f → w ∈ uhp →
    ((F.get t).run P w).1.Product R ((F.get u).run Q w).1 g

private instance : Nonempty Kit :=
  ⟨⟨fun {_} {_ _} _ _ t =>
    ⟨fun P _ => t.priced.run P 0, fun _ => 0⟩⟩⟩

def kit : Kit :=
  Classical.epsilon (fun F => Kit.Law F)

/-- Existence of compatible framings. -/
class FrontAPI : Prop where
  exists_kit : ∃ F, Kit.Law F

lemma law [FrontAPI] : Kit.Law (@kit) :=
  Classical.epsilon_spec FrontAPI.exists_kit

end

variable {L : Dial} {C D : DGCat.{0}} [Stable C] [Stable D]
abbrev Card.run (t : Card L C D) := (kit.get t).run
abbrev Card.lin (t : Card L C D) := (kit.get t).lin

end OAI.NumberTheory.Langlands.Probe
