module

public import OAI.NumberTheory.Langlands.LatticeModifications.YearTill
public import OAI.NumberTheory.Langlands.LatticeModifications.Backlit
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HolderVisible
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost

/-!
# Visibility from a registered teller
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.Filter Supply PIT Emission Teller Custodian Wall
open scoped Ac

variable {I : Type} {R : Roster} {S : Wall.Shape R}

namespace Custodian.Period.Till

variable {M : Machine I} {s : Station I} {v : Viewer M} {h : Holders v.lamp}
    {Q : Counter S s.F} {a : Period.Till s v h Q}

lemma Opened.visible (p : a.Opened) {t : ℝ} (ht : 0 < t) (w : 0 < a.era.W) :
    (a.sun t).Visible v s.U (t / a.era.W) := by
  refine ⟨a.era.scalar t,?_⟩
  filter_upwards [p.bank.sleeve] with i y X
  have : 0 ≤ (h i).width * (t / a.era.W) :=
    mul_nonneg (h i).pos.le (div_nonneg ht.le w.le)
  have b := y.valid.cost_alpha_le this X
  rw [mul_div_cancel_left₀ _ (h i).pos.ne'] at b
  exact ⟨p.acts t ht i X,b⟩

end Custodian.Period.Till

namespace Lander.Run.Registered

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {T : Theme I}
    {U : UFrame I} {F : Face} {Q : Counter S F}
    {x : Run E T} {m : T.Records}
    {a : Period.Till (m.station U F) (x.month m) (x.holder m) Q}
    {n : ℕ → ℕ}

lemma sight (h : x.Registered a n) : (x.month m).Sight U := by
  filter_upwards [h.opened.lamps] with i good X
  rw [good.ν_eval, show ((x.month m).lamp i).unit = 1 from h.ground.unit i, one_mul]

variable [Period.TillKit]

lemma backlight (h : x.Registered a n) :
    a.deposit.Backlight (F.light n) (a.price.depth / a.era.W) :=
  ⟨⟨_,_,h.fits,rfl⟩, h.sight,
    h.opened.visible h.opened.tiler.pos h.fits.ready.window,
    div_nonneg h.opened.tiler.pos.le h.fits.ready.window.le⟩

theorem backlit [Serre.Available.{0}] (h : x.Registered a n) :
    x.years.Backlit U m Q (F.light n) (a.price.depth / a.era.W) a.deposit.passbook :=
  ⟨_,_,h.backlight,rfl⟩

end Lander.Run.Registered
end OAI.NumberTheory.Langlands.LatticeModifications
