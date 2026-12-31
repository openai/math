module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Flat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Frame.Overlap


/-!
# Scene two-arm meet
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable [Ready t] [Serre.Available.{0}]
variable {A B : Shape} {ι κ : Type}
variable (m n : Machine (palette T))

variable (c d : Loom (palette T) m.A)

open Sum Board

private lemma away (h : Apart c d) :
    (base (m.take (c.pair d))).Away (.refl _) := by
  intro j l k p
  by_contra z
  obtain ⟨s,rfl⟩ := pins_support c j k p
  obtain ⟨t,e⟩ := pins_support d l _ z
  exact h j l s t e.symm

private lemma left :
    wing ((scene T).link m c) ⊤ =
    (flat m (spool (c.pair d))).eval
      (bar m.pins inl (inr ∘ inl) ⊓ bar c inl (inr ∘ inr ∘ inl)) := by
  rw [wing, link, tensor_left _ (spool d), (Move.assoc ..).eval, flat_eval]
  simp only [play, Rule.relabel_inf, relabel_bar]
  rfl

private lemma right :
    flipWing (wing ((scene T).link m d) ⊤) =
    (flat m (spool (c.pair d))).eval
      (bar m.pins inl (inr ∘ inl) ⊓ bar d inl (inr ∘ inr ∘ inr)) := by
  have b := (Move.refl (deck m)).pair (Move.braid (spool d) (spool c))
  rw [flipWing, wing, link, tensor_left _ (spool c), (Move.assoc ..).eval, flat_eval]
  refine (b.eval _).trans ?_
  simp only [play, Rule.relabel_inf, relabel_bar]
  rfl

lemma scene_meet (T : System t) : (scene T).Meet := by
  intro m c d h
  rewrite [flat_link m (c.pair d), left m c d, right m c d]
  have g := (base (m.take (c.pair d))).overlap (.refl (m.pins.pos ⊕ c.pos ⊕ d.pos))
    (flat_good m (c.pair d))
    (away m c d h) Rule.On.top
  simp only [inf_top_eq] at g
  exact g

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
