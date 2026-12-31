module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.ShadowFold
public import OAI.NumberTheory.Langlands.FundamentalCurve.Frame

/-!
# Movements on generic models

We ask movements on generic models to respect wires via finite
amplification and clear identifications. If the model is reused
at all poses we ask uniformity too.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame
open Shadow
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Wires A k} {P : Pool W.Live} {d : Model k P} {M : Type}

/-- Operator map is wordwise whiskering and clear identification. -/
def Clean (F : W.Frame d) (σ : P.I → P.I) (h : d.R → d.R) : Prop :=
  ∀ w v : P.Word, (∀ i ∈ w.rows, σ i ∈ v.rows) →
    ∃ (Y : W.C) (e : IsoA (w.obj ⊗ₒ Y) v.obj),
      0 < W.size Y ∧ W.score.Clear e.hom ∧
      ∀ x, h (F.put w x) = F.put v (e.inv ≫ₐ x ▷ₐ Y ≫ₐ e.hom)

/-- Good fold on a constant (all-generic) set of models. -/
structure CleanFold (F : W.Frame d) {B : Stage (fun _ : M => d)} (f : B.Fold) : Prop where
  uniform (a b) : f.atModel a = f.atModel b
  clean (a) : F.Clean f.row (f.atModel a)

