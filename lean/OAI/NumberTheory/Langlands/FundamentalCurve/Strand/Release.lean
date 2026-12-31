module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Springs
public import OAI.NumberTheory.Langlands.FundamentalCurve.BeamScene.Flash
public import OAI.NumberTheory.Langlands.SceneAPI

import OAI.NumberTheory.Langlands.Profile.Mass

/-! Launch on a trivial-group Lie level. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand
open ArithmeticIntersections Arith Tower.Level Set Gauge BeamScene

variable {B : Base} [Ambient B.R] {T : Tower B}
    {q : LieQuotient T.K} [Subsingleton q.G]

local notation "L" => Tower.Level.lie (T := T) q
local notation "M" => T.motion q

variable {w : ℝ} {t : Tape B.P w} {l : t.Label q.G}
    (h : BeamScene l (T.motion q))

include h

private lemma upper (x : (L).Pt) (I : Zone) (X : (L).H.C) (r)
    (k : ∀ y ∈ closure (I.cell x), y X ≤ r) {s} (hs : 0 < s) :
    barMeter l (m := M) x I 0 s X ≤ s * I.span * r := by
  rw [barMeter, I.zero q.G, zero_add]
  have g := h.band.zeroGrade (h.barOK I hs.le (lt_add_one _))
  refine (h.band.upper g _ _ (r := r) ?_).trans_eq ?_
  · rintro y ⟨z,hz,rfl⟩
    rw [tsub_zero] at hz
    refine k (z • x) ?_
    let f (z : (L).Z) := z • x
    have hc : Continuous f := continuous_id.smul continuous_const
    change z ∈ closure (Function.support (I.bar q.G s)) at hz
    refine (closure_mono ?_ : closure (f '' Function.support (I.bar q.G s)) ⊆
      closure (I.cell x)) (image_closure_subset_closure_image hc (mem_image_of_mem f hz))
    rintro _ ⟨u,p,rfl⟩
    change I.bar q.G s u ≠ 0 at p
    rw [I.bar_eq hs.le] at p
    split at p
    · rename_i r
      exact ⟨u,r,rfl⟩
    · exact (p rfl).elim
  · simp [I.mass q.G hs.le]

variable [Grid (Tower.Level.lie q)] [SlopeTensor B.R] [EvalPointKit B.R] [TotalOnKit B.R]
    [HavePointCore]

private lemma rove (p : B.Prelim) (level : (B.artin ScalarArtin.F).IsLevel)
    (law : (B.artin ScalarArtin.F).ContactLaw) {x : (L).Pt} (hx : Away x) :
    OrbitScene.Roving l M x := by
  apply h.toOrbitScene.roving p level law
  intro i e z r
  have eq : ((L).compactPt i e).pt = z • x := by
    apply WireSys.SubRightAct.Pt.injective
    exact ((L).point_compactPt i e).trans r
  exact hx.smul z (by rw [← eq]; exact ((L).compactPt i e).compact)

variable [Wind (Tower.Level.lie q)] [ResolutionAPI false]
    [B.Valid] [CompleteReplica B.R] [LinesInvertible B.R]
    [HaveTapeTransfer] [SlotJetAPI] [RectangleTheory] [SingleLevelActionAPI]

theorem springs (p : B.Prelim) (level : (B.artin ScalarArtin.F).IsLevel)
    (law : (B.artin ScalarArtin.F).ContactLaw) :
    ∃ g : (L).Pt → Zone → B.R.Place, Springs g := by
  have v := horiz_valid (L)
  have w := Wind.law («L» := (L))
  let i := (realizer (L)).toMap
  have build (x : (L).Pt) (I : Zone) :
      ∃ v : B.R.Place, Away x → v.weight = I.span ∧
        ∀ s, 0 < s → Plug i (barMeter l (m := M) x I 0 s) (s * I.span) (v.lock s) := by
    by_cases hx : Away x
    · obtain ⟨v,hv⟩ := (h.shutter x I w v (rove h p level law hx)).place i
      exact ⟨v,fun _ => hv⟩
    · exact ⟨B.compact none, fun k => (hx k).elim⟩
  choose g e using build
  refine ⟨g,fun hx I => (e _ I hx).1,?_,?_⟩
  · intro x hx I X r k s hs
    rw [(e x I hx).1]
    exact ((e _ I hx).2 s hs).bill X |>.trans_le (upper h _ _ _ _ k hs)
  · intro x hx I s ε hs he
    obtain ⟨f,full,cost⟩ := h.flash x I w v (rove h p level law hx) hs he
    change Gauge (L).H at f
    refine ⟨f,cost,fun z J shift => ?_⟩
    have ps := mul_pos (TimeGroup.scale_pos z) hs
    obtain ⟨f',a⟩ := (fare_gust z).sends f
    have meter := h.meter x J (u := 0) le_rfl ps.le
    have spent : f'.Spent (barMeter l (m := M) x J 0 (z.scale*s)) := by
      refine (spent_iff meter).mpr ?_
      rw [a.rank]
      exact (meter.read.iso a.iso.some.symm).trans (full z J shift 0 le_rfl)
    obtain ⟨f'',b⟩ := (unitFare i).sends f'
    have deep := (below_lock_iff _ ps.le).mp (((e x J hx).2 _ ps).below meter spent b)
    have d := b.deep_iff.mp deep
    rw [a.rank] at d
    exact d.iso (i.c.iso a.iso.some.symm)

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
