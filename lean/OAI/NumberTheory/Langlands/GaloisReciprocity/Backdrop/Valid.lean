module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.SceneDefs
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Sky.SlabLaw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Valid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape

/-!
# Backdrop validity
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop

open MeasureTheory.Langlands

open Filter FundamentalCurve

variable {B : Base} {T : Tower B} (c : Backdrop T)

/-- Validity and key consequences. Used for backdrops at any Lie level
constructed using the restored motion. -/
class Valid : Prop where
  cofinite : ∀ᶠ p in cofinite, c.good p
  level : c.m.IsLevel
  proj : T.Proj c.m (TimeGroup.map c.q.proj)
  retained {p} : c.good p → p ∈ c.m.retained
  law {p} : c.good p → c.m.law p = (haarProb c.q.G).map (fun k ↦ k * c.frob p * k⁻¹)
  conj {p} : c.good p → ∀ e, IsConj (c.m.h p e) (c.frob p)
  retained_ext : (T.motion c.q).retained ⊆ c.m.retained
  h_ext {p} : p ∈ (T.motion c.q).retained → c.m.h p = (T.motion c.q).h p
  seat_valid (A : T.Atlas) [A.Valid] [A.Unit] : (c.seat A).Valid
  seat_height (A : T.Atlas) [A.Valid] [A.Unit]
      (F : Profile c.sky.G) {w : ℝ} (hw : F.mass < w) :
    -((c.seat A).t.T w).d ((c.seat A).l.kernel w F) =
      (c.sky.energy F : EReal) + ↑((w - F.mass) * F.moment : ℝ)
  slabLaw : c.sky.SlabLaw

export Valid (cofinite level proj retained law conj retained_ext h_ext seat_valid seat_height slabLaw)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop
