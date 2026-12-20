/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Height
public import OAI.NumberTheory.RankCircuits.Assembly.Capped
public import OAI.NumberTheory.RankCircuits.Assembly.Grab
public import OAI.NumberTheory.RankCircuits.Flags.ViewMove

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth HX HX.Obj Square

set_option synthInstance.maxSize 4096

namespace Assembly

open Square Curve

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  {V : C.Obj} {V' : HPrime → H.Obj}

/-- Pairs of points (not flags) at normalized volume. `charge` bound
for normalized negative degree of binary-ish gate. `miss` tolerance
for truncated d₁ (at any specified cutoff) after transport by graph isomorphism.
Gate itself agrees with graph (indicator) in normalized d₁ through infinitesimal. -/
def Gauge (a : w.Bundle V V') (P Q : V.unitView.Pt) (miss charge : ℝ) :=
  ∀ k : ℝ, 0 < k → ∃ (u : V.Aut) (Z : (V ×ₕ V).Flag),
    Capped ((V.unitView.act u P).gap Q (G.ofReal k)) miss ∧
    Z.Within 0 1 ∧
    Z.d₁ u.graph.flag / V.volumeUnit ≺ 1 ∧
    Capped (-(a ×ᵥ a).dg Z / V.volumeUnit) charge
