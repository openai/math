module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Laws

/-! # Laws for generic arrows on wires -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires

open Filter Topology
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]

/-- Basic wire laws, on generic arrows and structural maps.
Fields accessible as e.g. `W.size_bip`. Further hypotheses
(e.g. packing) are separate. -/
class Laws (W : Wires A k) : Prop where
  scores {X Y : W.C} : (W.score (X := X) (Y := Y)).Laws
  seq {X Y Z : W.C} : W.score.Combo W.score W.score
    (fun (f : Mor X Y) (g : Mor Y Z) => f ≫ₐ g)
  whisker {X Y : W.C} (Z : W.C) : 0 < W.size Z →
    W.score.Pres W.score (W.size Z) (fun (f : Mor X Y) => f ▷ₐ Z)
  tensorPair {X X' Y Y' : W.C} (f : Mor X X') (g : Mor Y Y') :
    W.score.TensorPair W.score W.score f g (f ⊗ₐ g)
  inverse {X Y : W.C} (e : IsoA X Y) :
    W.score.Inverse W.score e.hom e.inv
  rank_full {X Y : W.C} {f : Mor X Y} :
    W.score.rank f = W.size X → W.score.rank f = W.size Y → ∃ e : IsoA X Y, e.hom = f
  size_bip (X Y) : W.size (bip X Y) = W.size X + W.size Y
  size_unit : W.size (tUnit W.C) = 1
  rank_map {X X' Y Y' : W.C} (f : Mor X X') (g : Mor Y Y') :
    W.score.rank (bip.map f g) = W.score.rank f + W.score.rank g

  clear_aid (X) : W.score.Clear (aid X)
  clear_inl (X Y) : W.score.Clear (bip.inl : Mor X (bip X Y))
  clear_inr (X Y) : W.score.Clear (bip.inr : Mor Y (bip X Y))
  clear_fst (X Y) : W.score.Clear (bip.fst : Mor (bip X Y) X)
  clear_snd (X Y) : W.score.Clear (bip.snd : Mor (bip X Y) Y)
  clear_tAssoc (X Y Z) : W.score.Clear (tAssoc X Y Z).hom
  clear_tBraid (X Y) : W.score.Clear (tBraid X Y).hom
  clear_tLUnit (X) : W.score.Clear (tLUnit X).hom
  clear_tRUnit (X) : W.score.Clear (tRUnit X).hom

  clear_scalar (a X) : W.score.Clear (W.scalar a X)
  scalar_one (X) : W.scalar 1 X = aid X
  scalar_mul (a b X) : W.scalar (a*b) X = W.scalar b X ≫ₐ W.scalar a X
  scalar_add (a b X) : W.scalar (a+b) X = W.scalar a X + W.scalar b X
  scalar_nat {X Y : W.C} (a) (f : Mor X Y) : W.scalar a X ≫ₐ f = f ≫ₐ W.scalar a Y
  scalar_whisker (a X Y) : W.scalar a X ▷ₐ Y = W.scalar a (X ⊗ₒ Y)

  /-- Closed height sublevels and rank-completeness at bounded height. -/
  complete_height {X Y : W.C} (b : ℝ) (f : ℕ → Mor X Y) :
    (∀ n, W.score.rat (f n) ∧ W.score.height (f n) ≤ b) →
    (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, W.score.rank (f m - f n) ≤ ε) →
    ∃ g, W.score.rat g ∧ W.score.height g ≤ b ∧ Tendsto (fun n => W.score.rank (f n - g)) atTop (𝓝 0)
  closed_strictAt {X Y : W.C} (p) (f : ℕ → Mor X Y) (g : Mor X Y) :
    (∀ n, W.score.StrictAt p (f n)) → W.score.rat g →
    Tendsto (fun n => W.score.rank (f n - g)) atTop (𝓝 0) →
    W.score.StrictAt p g

attribute [instance] Laws.scores

export Laws (scores seq whisker tensorPair inverse rank_full size_bip size_unit rank_map clear_aid
  clear_inl clear_inr clear_fst clear_snd clear_tAssoc clear_tBraid clear_tLUnit clear_tRUnit
  clear_scalar scalar_one scalar_mul scalar_add scalar_nat scalar_whisker complete_height
  closed_strictAt)
