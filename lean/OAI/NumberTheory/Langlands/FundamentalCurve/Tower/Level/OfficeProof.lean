module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Office
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Widen
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveAria.PairingAria
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Trek
import OAI.NumberTheory.Langlands.ED.IsScore.ScoreOps
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Widening the aria and opening the office
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level}
open ED
variable [SecondCountableTopology T.K] [Division]
variable {d : Type} [Fintype d]
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
open Filter

variable [B.Valid] [T.Valid] [HaveSpectrum]
variable [BasedUniqueAPI] [ResolutionAPI false] [T.FeeLift] [B.R.Spot]
variable [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.WindowDepth]

omit [SecondCountableTopology T.K] in
lemma mount {c : L.Casing l d} (h : c.OK) (w f Y p m e)
    (hm : (lie q).Move ((lie q).wire Y) (c.input w f 0)
      ((lie q).note p m) ((lie q).note p e) e) :
    ∃ X : L.Spool, L.Move X.h (c.slot w f 0) (L.note p m) (L.note p e) e := by
  have widen (a) : (lie q).note p a ∘ restrictCompactPt h.le = L.note p a := by
    funext x
    simp only [Function.comp_apply, note, label_restrictCompactPt]
  have k := hm.map_one (routing_rise h.le h.map)
  rw [widen,widen] at k
  exact ⟨Spool.hard L Y, k.pre (c.map.ciso Y).symm⟩

variable [SetupPricesAPI] [HaveAria] [LevelSourceAPI] [HaveBraidFee]
variable [L.Outlook] [L.BenchKit] [L.MillLaws] [L.Coffers]

lemma pass (a : L.LiftAction) (s : L.Studio l) {u} (tip : l.Tip u 1)
    (g : Profile q.G) {p} (hp : p ∈ t.uses) {ε} (he : 0 < ε) :
    ∀ᶠ n in atTop, s.Pass (u n) g p ε := by
  filter_upwards [HaveAria.radix s.setup tip hp g.mass he] with n hn
  intro S F U k d _ c h ha
  obtain ⟨V,pV,dV⟩ := ha
  have hV : (u n).mass + g.mass < c.eff ((u n).mass + g.mass) V :=
    lt_add_of_pos_right _ dV
  exact {
    toReads := h.reads k.slot.ok k.cap.ok k.pos rfl
    zero := h.valid.score.zero_mem k.pos
    move := by
      obtain ⟨Y,hm⟩ := hn (h.valid.obj 0) g.mass_nonneg le_rfl
        (show _ + c.F.shift 0 = _ from by rw [h.valid.score.zero,add_zero])
      exact mount h _ _ Y _ _ _ hm
    sandwich :=
      ⟨_,⟨V,add_pos k.pos dV,pV,h.high a k.slot k.cap k.erodes k.caps k.sep hV⟩,
        fun _ lt => h.low k.slot k.cap k.pos k.upper k.caps rfl
          (lt.trans_eq (h.rank k.slot.ok 0))⟩
  }

variable [ParadeAPI] [PennantAPI] [ParadeLiftAPI]

public theorem boxOffice (a : L.LiftAction) : L.BoxOffice where
  opens s := {
    fit := by
      intro d _ F hf
      obtain ⟨m,hm⟩ := exists_wider s.le
      have v := Outlook.ambient_valid L
      exact ⟨⟨F,m⟩,⟨s.le,hm,s.setup,hf,ParadeAPI.facts s.setup v hf,
        fun W => PennantAPI.facts s.setup (hf.obj W),ParadeLiftAPI.liftKit s.setup v hf false⟩,
        rfl⟩
    pass := fun tip g _ hp _ he => pass a s tip g hp he
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
