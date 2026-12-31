module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Casing.OK.Bottom
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Bobbin.Receipt
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# High split comparisons
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Casing.OK

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level}
open ED
variable [Division]
variable {d : Type} [Fintype d]
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
variable {c : L.Casing l d} {w : ℝ} {f g : Profile q.G} {W : Width d}
variable (h : c.OK)
include h

public abbrev turn (h : c.OK) (f : Profile q.G) (z : L.Z) :=
  f.right (TimeGroup.map (projOfLE h.le) z)

@[expose] public def price (h : c.OK) (f g : Profile q.G) (z : L.Z) :=
  l.rebate (h.turn f z) g

public lemma badge_turn (hf : l.Badge f) (z : L.Z) : l.Badge (h.turn f z) :=
  ⟨(h.lift.pennant 0).slotOK_right hf.ok _,hf.lsc.comp (continuous_id.mul_const _)⟩

lemma badge (W) (hf : l.Badge f) : (c.F W).label.Badge f :=
  ⟨by rw [(h.pennant W).slotOK]; exact hf.ok,hf.lsc⟩

lemma rebate (W) (hf : l.Badge f) (hg : l.Badge g) (e : f ⊓ g = 0) :
    (c.F W).label.rebate f g = l.rebate f g := by
  unfold Tape.Label.rebate
  rw [(h.pennant W).cost hf.reg, (h.pennant W).cost hg.reg,
    (h.pennant W).cost (Tape.Label.together h.setup hf.reg hg.reg e)]

variable [SetupPricesAPI] [L.Outlook] [ResolutionAPI false]
variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [L.BenchKit] [L.MillLaws]
variable [LevelSourceAPI] [HaveBraidFee] [L.Coffers]

public lemma high (a : L.LiftAction) (hf : l.Badge f) (hg : l.Badge g)
    {F : Pattern (TimeGroup q.G)} (er : Contact.Erodes f F.toProfile g)
    {U : Pattern (TimeGroup q.G)} (cp : Contact.Caps f g U.toProfile)
    {S : Set L.Z} (sep : ∀ z, z ∉ S → h.turn f z ⊓ g = 0)
    (wide : f.mass + g.mass < c.eff w W) :
    (c.horn w g W).High (c.horn w f W) (F.pull (projOfLE h.le)) (U.pull (projOfLE h.le))
      (windowClaim h.le f g) S (h.price f g) := by
  have ef : f.mass < c.eff w W := by linarith [g.mass_nonneg]
  have eg : g.mass < c.eff w W := by linarith [f.mass_nonneg]
  have hw := f.mass_nonneg.trans_lt ef
  have b := h.bobbin hw hg.ok
  have sf := h.inscribes hw hf ef.le b
  have sg := h.inscribes hw hg eg.le b
  refine Bobbin.high sf sg (h.epic hw hg.ok eg) er cp wide.le ?_
  intro z hz
  have hd := h.badge_turn hf z
  rw [price, ← h.rebate W hd hg (sep z hz)]
  exact Bobbin.credit (h.pennantSetup W) sf sg (h.epic hw hf.ok ef) a z rfl
    (h.badge W hd).reg (h.badge W hg).reg (sep z hz) (by simpa [turn])

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Casing.OK
