module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Corner
public import OAI.NumberTheory.Langlands.FundamentalCurve.Frame

/-!
# Wire split hypotheses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires

open Shadow
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k] (W : Wires A k)

/-- Strict fork splitting of kernel and quotient of any horizontal rational
operator, after amplification. -/
abbrev KerSplit : Prop :=
  HasKerSplit (fun X => 0 < W.size X) (fun _ _ => W.score.rat) (fun _ _ => W.score.Strict)

/-- After amplification a smaller wire fits as a clear summand. -/
def ClearRoom : Prop :=
  ∀ ⦃X Y : W.C⦄, W.size Y ≤ W.size X →
    ∃ (S : W.Live) (c : Corner (X ⊗ₒ S.val) (Y ⊗ₒ S.val)),
      W.score.Clear c.i ∧ W.score.Clear c.p

variable {W} {P : Pool W.Live} {M : Type} {m : M → Model k P}

/-- Background operators are determined by their generic value. The latter are a
rectangular class of horizontal maps including strict ones. -/
structure Frame.Pure (B : Stage m) (a : M) (F : W.Frame (m a)) (ok : Allowed W.C) :
    Prop where
  rat {X Y} {f : Mor X Y} : ok f → W.score.rat f
  strict {X Y} {f : Mor X Y} : W.score.Strict f → ok f
  seq {X Y Z} {f : Mor X Y} {g : Mor Y Z} : ok f → ok g → ok (f ≫ₐ g)
  inj {s x y} : x ∈ B.bg s → y ∈ B.bg s → x a = y a → x = y
  image (w : P.Word) (f : Mor w.obj w.obj) :
    (∃ x ∈ B.bg w.rows, x a = F.put w f) ↔ ok f
