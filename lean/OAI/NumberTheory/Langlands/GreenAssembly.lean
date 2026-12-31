module

public import OAI.NumberTheory.Langlands.Base.Glass.GreenLoss
public import OAI.NumberTheory.Langlands.PrepAssembly
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelArtin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness
import OAI.NumberTheory.Langlands.Profile.Touching
import OAI.NumberTheory.Langlands.ArithmeticIntersections.MarkSqueeze

public section

namespace OAI.NumberTheory.Langlands.Base.Glass

open _root_.MeasureTheory ArithmeticIntersections Arith Profile
open scoped ENNReal

variable {B : Base} {F : GField} [IsCompactLie F.G] {L} {t : Tape B.P L}
  {l : t.Label F.G} (h : Glass l)
  {H A C : Profile F.G} {w : ℝ}
variable [SlopeKit B.R]

private lemma desc {v : B.R.Place} {e : v.Eval} {X Y} {f : Mor X Y}
    (hf : f.Epic) {s} (k : e.Done X s) : e.Done Y s :=
  (e.done_iff _ _).mpr (le_antisymm
    ((e.slope_le_of_epic hf s).trans_eq ((e.done_iff _ _).mp k)) (e.slope_nonneg _ _))

include h

private lemma no_leak (ok : l.BraidOK w 0 A C) (e : B.infinity.Eval) {s}
    (k : e.Done (l.BraidCost w 0 A C) s) (q : Leaks (B.conj F e) A C) : False := by
  obtain ⟨X,U,x,xa,n,o,c,b⟩ := q (max s 0)
  have z := ok.down (h.mech.step x) ok.right xa le_rfl
  obtain ⟨_,p⟩ := h.mech.onto ok z xa le_rfl
  obtain ⟨m,f⟩ := h.braid.braid_mark z
  have d := (desc p k).push m
  rw [f] at d
  refine (ENNReal.ofReal_lt_ofReal_iff ?_ |>.mpr ((le_max_left s 0).trans_lt b)).not_ge ?_
  · exact (le_max_right ..).trans_lt b
  exact (h.erosion (i := none) e z.left z.right z.left_lt o c).le_of_done d
    (h.mech.rank_pos z.left z.left_lt n)

lemma necessity (ok : l.BraidOK w 0 A C) (a : A.OpenStep) (c : C.OpenStep)
    (e : B.infinity.Eval) {s} (k : e.Done (l.BraidCost w 0 A C) s) :
    Disjoint (tsupport A) (tsupport C) := by
  by_contra bad
  rcases leaks_touch (B.conj F e) a c bad with q | q
  · exact no_leak h ok e k q
  obtain ⟨i⟩ := h.mech.mirror ok
  exact no_leak h ok.sw e (desc i.hom_epic k) q

variable [TotalOnKit B.R] [PrefixKit B.R]

omit [PrefixKit B.R] in
theorem formula (ok : l.BraidOK w H A C) : B.GreenFormula F l w H A C where
  left := h.mech.target ok
  right := h.mech.source ok
  induced := h.mech.comm ok
  monic := h.braid.monic ok
  torsion := h.braid.torsion ok
  finite _ e := (h.upper_loss e ok).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h.finite_depth e ok))
  loss i e := by rw [← h.moment.depth F i e (h.cone ok)]; exact h.loss e ok
  loss' i e := by
    rw [← swap e, ← h.moment.depth F i e (h.cone ok)]
    exact h.loss e ok
  exhausts := h.exhausts ok
  upper _ e := h.upper e ok
  necessity := by rintro rfl; exact h.necessity ok

theorem green : B.GreenLaw F l where
  slots := h.mech.slots
  step := h.mech.step
  sigmaFinite _ e := sigmaFinite e
  slot_ok := h.mech.ok
  rational hx hw := h.mech.ri ⟨hx,hw⟩
  erosion_integrable _ e _ := h.integrable e
  braid := h.formula
  erosion _ e := h.erosion e
  window _ e := h.window e

end OAI.NumberTheory.Langlands.Base.Glass

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

theorem GreenTheory.assemble [ContactTheory] [MomentTheory] [ArtinLevelAPI]
    [HaveTapeTransfer] [ModesTheory.{0}] [WaveTheory.{0}] [Jet.SetupAPI] [SlotsAPI]
    [HaveTiltTrick]
    [∀ R : Arith, SlopeTensor R] [∀ R : Arith, TotalOnKit R] [∀ R : Arith, PrefixKit R] :
    GreenTheory where
  exists_artin_tape B _ F := by
    obtain ⟨_,_,f,p⟩ := (ArtinLevelAPI.level B F).exists_witness
    exact ⟨_,_,_,f,_,p,.of_forall fun _ => rfl⟩
  greenLaw B _ F _ _ _ h :=
    Base.Glass.green ⟨h.mechanic, B.momentLaw, contactLaw (ArtinLevelAPI.level B F), h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
