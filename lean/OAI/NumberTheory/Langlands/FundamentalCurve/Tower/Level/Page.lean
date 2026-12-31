module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Compact
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Craft
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Transverse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Credit

/-!
# Evaluation page: data at one width
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
variable {X Y : L.Spool}
@[expose] public section

/-- Frame to a spool (either end of an evaluation). -/
abbrev Wrap (A : L.H.B) (X : L.Spool) := IsoA (L.H.gen A) X.gen

def Wrap.Strict {A : L.H.B} (j : Wrap A X) : Prop := Bundle.StrictIso A X.h j

open _root_.MeasureTheory
open scoped ENNReal

/-- Total compact charge corresponding to given local losses. -/
def payoff (L : T.Level) (v : L.CompactPt → ℝ≥0∞) : ℝ :=
  ∑' i, (∫⁻ x, v x ∂(L.compactLaw i)).toReal

/-- Integrated window statement in frames. -/
class Coffers (L : T.Level) : Prop where
  cash {X Y : L.Spool} {A C : L.H.B} {i : Wrap A X} {j : Wrap C Y} {f : Mor A C}
    {d bill} (hi : i.Strict) (hj : j.Strict)
    (hc : L.wires.Capped d bill (X.send Y (i.inv ≫ₐ L.H.gen.map f ≫ₐ j.hom)))
    (ht : IsTorsion (L.H.obj.map f).range.quot) :
    L.transverse.Credit f (L.payoff bill)

/-- The source is constant, target varies over relative pose, frame fixed to X. -/
structure Page (X : L.Spool) where
  base : L.H.B
  slot : L.Z → L.H.B
  eval (z) : Mor base (slot z)
  frame (z) : Wrap (slot z) X

namespace Page

variable (P Q : Page X)

/-- Evaluation in frame. -/
def plot (z : L.Z) : Mor (L.H.gen P.base) X.gen :=
  L.H.gen.map (P.eval z) ≫ₐ (P.frame z).hom

/-- High-page certificate. -/
structure Peak (F U : Pattern L.Z) (Ω : Wires.Claim L.ground) (S : Set L.Z) (c : L.Z → ℝ) : Prop where
  strict (z) : (P.frame z).Strict
  payment (z) : z ∉ S → U z = 0 → L.payoff (Ω z 1) = c z
  view : ∃ (Y : L.Spool) (q : Mor (L.H.gen P.base) Y.gen) (t : L.Z → Mor Y.gen X.gen),
    Bundle.Strict P.base Y.h q ∧ Y.Sings X F U Ω t ∧ ∀ z, P.plot z = q ≫ₐ t z

/-- Low-page certificate at rank threshold r. -/
def Pit (U : Pattern L.Z) (Ω : Wires.Claim L.ground) (r : ℝ) : Prop :=
  ∃ (Y Z : L.Spool) (q : Mor Y.gen (L.H.gen P.base)) (t : L.Z → Mor X.gen Z.gen),
    r < Y.h.rank ∧ Bundle.Strict Y.h P.base q ∧ X.Crafted Z t ∧
    Y.Nods Z U Ω (fun z => q ≫ₐ P.plot z ≫ₐ t z)

structure Rises : Prop where
  peak {F U Ω S c} : Q.Peak F U Ω S c → P.Peak F U Ω S c
  pit {U Ω r} : P.Pit U Ω r → Q.Pit U Ω r

lemma Rises.refl : P.Rises P := ⟨id,id⟩

lemma Rises.trans {P Q R : Page X} (h : P.Rises Q) (k : Q.Rises R) : P.Rises R :=
  ⟨h.peak ∘ k.peak,k.pit ∘ h.pit⟩

variable (S : Set L.Z) (c : L.Z → ℝ) (b : ℝ)

/-- Numerical page target. -/
structure Budget : Prop where
  rank : Bundle.rank P.base = X.h.rank
  cost (z) : z ∉ S →
    L.H.deg (L.H.obj (P.slot z)) - L.H.deg (L.H.obj P.base) - c z ≤
      (b * (z.scale+1)) * X.h.rank

end Page

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
