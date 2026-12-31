module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.EncoreGala
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.RunAtlas
public import OAI.NumberTheory.Langlands.BraidPrep
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCylRules.CylAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Shuttle
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Eddy
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-!
# Staging at the full level by booking a Lie festival
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open LieTheory.Langlands

open ArithmeticIntersections ED Filter _root_.Topology

variable {B : Base} {T : Tower B} {q : LieQuotient T.K}

private lemma surj : Function.Surjective (TimeGroup.map q.proj) := by
  rintro ⟨t,y⟩
  obtain ⟨x,rfl⟩ := q.proj_surjective y
  exact ⟨⟨t,x⟩,rfl⟩

private lemma marginDown {a b : Pattern (TimeGroup q.G)}
    (h : (a.pull q.proj).Margin (b.pull q.proj)) : a.Margin b := by
  intro y hy
  obtain ⟨x,rfl⟩ := surj y
  exact h x hy

variable [B.Valid] [BraidPrepTheory] [SetupPricesAPI]

private lemma badge {t : Tape B.P (1/50)} {l : t.Label q.G}
    (k : l.RunSetup (T.motion q))
    {b : Pattern (TimeGroup q.G)} (hb : b.IsProfile) (sm : Smooth b.height)
    (f : Flash (b.pull q.proj)) : l.Badge b.toProfile := by
  have s : l.Speaks (T.motion q) := ⟨k.full,_,k.toPhase,Eventually.of_forall fun _ => rfl⟩
  have e := (braidPrep s).smooth (f := b.toProfile)
    ⟨sm,hb.cylTest.hasCompactSupport⟩
  have el : l.Eligible b.toProfile := ⟨e.regular⟩
  refine ⟨k.prices.slotOK_iff.mpr ⟨el,.inr ?_⟩,e.lsc⟩
  obtain ⟨r,hr⟩ := f
  obtain ⟨d,m⟩ := b.isCompact.bddAbove_image hb.cutoff.continuous.continuousOn
  let I : FBand (1/50) := ⟨r,r+1/50,by linarith,by linarith⟩
  let R : Box (1/50) := ⟨I,max 1 d,lt_max_of_lt_left zero_lt_one⟩
  refine ⟨R,fun y => ?_⟩
  change b y ≤ _
  by_cases h : y ∈ b.carrier
  · have hy : y.1.toAdd ∈ I.region := by
      obtain ⟨x,rfl⟩ := surj y
      exact ⟨(hr x h).1,(hr x h).2.le⟩
    rw [R.profile_apply, ite_eq_left hy]
    exact (m ⟨y,h,rfl⟩).trans (le_max_right _ _)
  · rw [Pattern.of_notMem h]
    exact R.profile.nonneg _

variable [B.R.NeutralTensor] [T.Valid] [Division] [HaveHeightSpectrum]
variable [SecondCountableTopology T.K] [(full : T.Level).Booking]
variable [HaveCylRules] [HaveAtlas] [BaseFormCompleteAPI]
attribute [local instance low] InnerProductSpace.complexToReal

public theorem gala : Gala (full : T.Level) where
  plays p {a b c} ha hb hc ab bc short {S} s {t} pay f {ε} e := by
    let D := √f.scale + 1
    have d : 1 ≤ D := le_add_of_nonneg_left (Real.sqrt_nonneg _)
    have d' := zero_lt_one.trans_le d
    let δ := ε / D / 2
    have pos : 0 < δ := half_pos (div_pos e d')
    have de : δ ≤ ε :=
      (half_le_self (div_pos e d').le).trans (div_le_self e.le d)
    obtain ⟨q,near,⟨a,pa,_,rfl⟩,⟨b,pb,sm,rfl⟩,c,pc,_,rfl⟩ :=
      (((tendsto_up_down t).eventually (Metric.ball_mem_nhds t pos)).and
        ((HaveCylRules.desc ha).and ((HaveCylRules.desc hb).and (HaveCylRules.desc hc)))).exists
    obtain ⟨A,_,_⟩ := HaveAtlas.valid T
    let l : A.tape.Label q.G := A.proj (.lie q)
    let j : (full : T.Level).Studio (q := q) l := ⟨(lie q).le_full,A.runSetup q⟩
    obtain ⟨u,h⟩ := j.setup.exists_tip 1
    have g := badge j.setup pb sm short
    have w := wager j h pa pb pc (marginDown ab) (marginDown bc) g s
    have k : (lie q).Pays (downLoom j.le t) b.toProfile := Pays.down j.le pay
    obtain ⟨n,r,m⟩ :=
      ((Booking.sells j h p (by simp [A.uses]) g k δ ε pos de).and w).exists
    rw [Pattern.toProfile_pull, Profile.mass_pull _ q.proj q.proj_surjective]
    apply r m
    intro x hx
    have dx : √x.scale ≤ D := by
      rcases hx with h1 | h2
      · rw [h1,TimeGroup.scale_one,Real.sqrt_one]; exact d
      · rw [show x = f from h2]
        exact le_add_of_nonneg_right zero_le_one
    apply (mul_le_mul dx (add_le_add le_rfl (Metric.mem_ball.mp near).le)
      (add_nonneg pos.le dist_nonneg) d'.le).trans
    exact le_of_eq (by rw [show δ = _ from rfl, add_halves, mul_div_cancel₀ _ d'.ne'])

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
