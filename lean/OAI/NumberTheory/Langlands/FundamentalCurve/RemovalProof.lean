module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.BoardBuilder
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.Sample.SampleLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mixed

import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.BoardCarry
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.Switchboard.BoardRank
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.RawPP.Length.LengthExchange
import OAI.NumberTheory.Langlands.Profile.ConvDense

/-! Putting the switchboard and readings together. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open ArithmeticIntersections Arith

class RemovalCore : Prop where
  assumeHaveTight : HaveTight
  assumeWindowCore : WindowCore
  assumeRectangleTheory : RectangleTheory
  assumeHaveCanSpec : HaveCanSpec
  assumeHaveMixed : HaveMixed
  assumeChamberGrade : ChamberGrade
  assumeHaveTapeDepth : HaveTapeDepth
  assumeTangentAPI : TangentAPI
  assumeAJHorizontal : AJHorizontal

namespace RemovalCore
attribute [instance] assumeHaveTight
attribute [instance] assumeWindowCore
attribute [instance] assumeRectangleTheory
attribute [instance] assumeHaveCanSpec
attribute [instance] assumeHaveMixed
attribute [instance] assumeChamberGrade
attribute [instance] assumeHaveTapeDepth
attribute [instance] assumeTangentAPI
attribute [instance] assumeAJHorizontal
end RemovalCore

namespace Tower.Atlas
open Slot Level.IsTape
open ArithmeticIntersections Arith
open scoped Ac

attribute [local implicit_reducible] NNReal.toReal

variable [RemovalCore]
    {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K]
    {L : T.Level} (A : T.Atlas) [A.Valid]
    {X Y E : B.R.N} {w u : NNReal}
    {a b f g H : Profile L.K} {x : (T.prod Bool).pred X}


variable {χ : L.CompactPt} {δ ε : ℝ} {s : Sample L}

omit [RemovalCore] [B.Valid] [B.R.NeutralTensor] [T.Valid] [SecondCountableTopology T.K] in
private lemma used (p) : p ∈ A.tape.uses := by rw [A.uses]; trivial

private lemma K_pre (hs : s.At χ) {q} (hv : some q ≠ χ.label)
    (hu : w ≤ u) (hf : f.mass ≤ w) :
    s.pre (A.rad q w.property u.property) (s.sp ((A.proj_isTape L).kernel u f)) =
      s.sp ((A.proj_isTape L).kernel w f) := by
  rcases hs with rfl|rfl|⟨v,e,d,hχ,_,rfl⟩
  · exact ((A.proj_isTape L).skid_id (A.used q)).pre_kernel hf hu
  · exact ((A.proj_isTape L).skid_residue (A.used q) χ hv).pre_kernel hf hu
  · rw [← hχ,Level.label_compactPt] at hv
    exact ((A.proj_isTape L).skid_eval (A.used q) hv e d).pre_kernel hf hu

private lemma width (hs : s.At χ) {q} (hv : some q ≠ χ.label)
    (hu : w ≤ u) (hab : a ≤ b) (hb : b.mass ≤ w)
    (hx : (Stage L).mem x) :
    s.map (X ◁ₐ A.rad q w.property u.property) (s.sp (A.mixed L w a b x)) ⊔
      s.sp (A.mixed L u a b ⊥) =
      s.sp (A.mixed L u a b x) := by
  let r := X ◁ₐ A.rad q w.property u.property
  have hb' : b.mass ≤ u := hb.trans hu
  have t := hs.trial
  rw [A.mixed_bot hab hb']
  apply eq_of_le_of_rk_ge
  · refine sup_le (t.inc _ ?_) (t.mono (A.wall_le hab hb' hx))
    rw [← (L.lane false).app_le_app,(L.lane false).app_map,
      A.lane_mixed _ hb hx,A.lane_mixed _ hb' hx]
    have tr := A.pairLaws.transport (fits_pull hb) hu q
    have tra := A.pairLaws.transport (fits_pull ((Profile.mass_le_mass hab).trans hb)) hu q
    exact le_sup_left.trans (tr.grade_map tra (early hab) (A.ready_pair hb)
      (A.ready_pair hb') x).le
  · have pre : s.pre r (s.sp (A.wallK L u b X)) = s.sp (A.wallK L w b X) := by
      rw [wallK,t.lcyl,← s.ten.lcyl_pre,A.K_pre hs hv hu hb,wallK,t.lcyl]
    have e := s.len.exchange r (s.sp (A.mixed L w a b x)) (s.sp (A.wallK L u b X))
    rw [pre,inf_eq_right.mpr (t.mono (A.wall_le hab hb hx))] at e
    simp only [← RankPP.rk_eq,t.rank] at e
    rw [A.rk_mixed hab hb hx,A.rk_wall hb,A.rk_wall hb'] at e
    rw [t.rank,A.rk_mixed hab hb' hx]
    linarith only [e]

variable (t : Sample.Trial χ s)
    (D : Switchboard (A.proj_isTape L) χ H δ)

include t

omit [RemovalCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K] in
private lemma withWire_eq (w : NNReal) (E a b) (x : (T.prod Bool).pred X) :
    A.withWire s w E a b x =
      s.sp (L.unary.ten.cyl12 E (A.mixed L w a b x)) := by
  rw [withWire,TensorPP.cyl12,t.iso,t.cyl]

private lemma rk_with (hab : a ≤ b) (hb : b.mass ≤ w) (hx : (Stage L).mem x) :
    rk (A.withWire s w E a b x) = s.d * L.unary.mass E *
      (A.tape.mult * (b.mass-a.mass) * rk x + A.tape.mult * (w - b.mass) * L.unary.mass X) := by
  rw [withWire,s.rk_map_hom,t.rk_cyl,t.rank,A.rk_mixed hab hb hx]; ring

private lemma arrow (g : Profile L.K) : IsArrow s.toRawPP (s.sp (D.op g)) := by
  apply arrow_of_large
  · rw [← t.top,t.rank,t.rank]
    exact mul_le_mul_of_nonneg_left (D.large g) t.nonneg
  · symm
    apply eq_of_le_of_rk_ge bot_le
    apply (t.mulVal _).trans
    rw [(D.graph g).2,L.unary.rk_bot,mul_zero,s.rk_bot]

private lemma sent (hab : a ≤ b) (hf : D.F + b ≤ g) (hx : (Stage L).mem x) :
    s.image (flank s.ten X (s.sp (D.op g))) (A.withWire s g.tightWidth D.E a b x) ≤
      A.withWire s g.tightWidth D.E (D.F+a) (D.F+b) x := by
  have h := A.arrow t D g
  have h₀ : IsArrow L.unary.toRawPP (D.op g) := A.arrow (Sample.trial_before χ) D g
  have e : s.sp (flank L.unary.ten X (D.op g)) = flank s.ten X (s.sp (D.op g)) := by
    rw [flank,t.iso,t.lcyl]; rfl
  rw [← e,A.withWire_eq t,A.withWire_eq t]
  apply le_trans _ (t.mono (A.mixed_action D hab hf hx))
  refine sp_image t.obs (arrow_flank _ _ h₀) ?_ _
  exact show IsArrow _ (s.sp _) from e.symm ▸ arrow_flank s.ten X h

private lemma ker_bound (g : Profile L.K) (X) (hd : 0 ≤ δ)
    (he : A.tape.mult * (4 * δ) ≤ ε) :
    rk (s.ker (flank s.ten X (s.sp (D.op g)))) ≤
      (s.d * L.unary.mass X * L.unary.mass D.E) * (A.tape.mult * D.F.mass + ε) := by
  rw [ker_flank,t.rk_lcyl]
  have k := (t.ker _).trans (mul_le_mul_of_nonneg_left (D.sharp g hd) t.nonneg)
  refine (mul_le_mul_of_nonneg_right k (L.unary.mass_nonneg X)).trans ?_
  have n := mul_nonneg (mul_nonneg t.nonneg (L.unary.mass_nonneg X)) D.pos.le
  have m := (A.proj_isTape L).tape.mult_pos
  change 0 < A.tape.mult at m
  have l : H.mass + 3 * δ ≤ D.F.mass + 4 * δ := by linarith only [D.close]
  have l' : A.tape.mult * (H.mass + 3 * δ) ≤ A.tape.mult * D.F.mass + ε :=
    (mul_le_mul_of_nonneg_left l m.le).trans (by rw [mul_add]; gcongr)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l' n)
  exact le_of_eq (by ring)

omit [RemovalCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K] t in
private lemma triangle {r : s.pred (bip X X)} (hr : IsArrow s.toRawPP r)
    {p q u : s.pred X} {c drop extra : ℝ}
    (hk : rk (s.ker r) ≤ c * (drop + ε)) (he : c * extra ≤ c * ε)
    (hl : s.image r p ≤ u) (hl' : q ≤ u)
    (rp : rk p = rk u + c * drop) (rq : rk u = rk q + c * extra) :
    s.Triangle r p q u (c * ε) (c * drop) (c * extra) :=
  ⟨hl,hl', by linarith only [hk,rp,image_rk hr p], by linarith only [rq,he],rp,rq⟩

private lemma charts (hd : 0 ≤ δ) (he : A.tape.mult * (4 * δ) ≤ ε)
    {G : Profile L.K} (hg : H + G ≤ g) :
    A.Charts s g.tightWidth D.E (D.op g) H D.F G ε := by
  have r := A.arrow t D g
  refine ⟨r, fun X => arrow_flank s.ten X r, ?_⟩
  intro a b hab hb X x hx
  have hb' := (add_le_add le_rfl hb).trans hg
  have h := (add_le_add D.le le_rfl).trans hb'
  have hb0 := le_add_self.trans h
  apply triangle (arrow_flank s.ten X r) (A.ker_bound t D g X hd he)
  · have n := mul_nonneg (mul_nonneg t.nonneg (L.unary.mass_nonneg X)) D.pos.le
    apply mul_le_mul_of_nonneg_left _ n
    apply le_trans _ he
    exact mul_le_mul_of_nonneg_left (by linarith only [hd,D.close]) (A.proj_isTape L).tape.mult_pos.le
  · exact A.sent t D hab h hx
  · rw [withWire,withWire]
    exact s.map_mono _ (s.ten.cyl_mono _ (t.mono (A.mixed_le
      (add_le_add D.le le_rfl) (add_le_add D.le le_rfl) (add_le_add le_rfl hab)
      (Profile.mass_le_mass hb') hx)))
  · rw [A.rk_with t (w := g.tightWidth) hab (Profile.mass_le_mass hb0) hx,
      A.rk_with t (w := g.tightWidth) (add_le_add le_rfl hab) (Profile.mass_le_mass h) hx]
    simp only [Profile.mass_add]; ring
  · rw [A.rk_with t (w := g.tightWidth) (add_le_add le_rfl hab) (Profile.mass_le_mass h) hx,
      A.rk_with t (w := g.tightWidth) (add_le_add le_rfl hab) (Profile.mass_le_mass hb') hx]
    simp only [Profile.mass_add]; ring

omit t

omit [RemovalCore] [B.Valid] [B.R.NeutralTensor] [T.Valid] [SecondCountableTopology T.K] in
private lemma pad (hf : f.mass ≤ w) : ∃ g ≥ f, w = g.tightWidth := by
  obtain ⟨p,m,_⟩ := Profile.exists_dual_mass_one (G := L.K) Filter.univ_mem
  let c : NNReal := ⟨w - f.mass, sub_nonneg.mpr hf⟩
  refine ⟨f + c • p, le_self_add, NNReal.eq ?_⟩
  change (w : ℝ) = Profile.mass _
  rw [Profile.mass_add,Profile.mass_smul,m,mul_one]
  exact (add_sub_cancel _ _).symm

private theorem cert : A.Removal L where
  horizontal := ⟨L.lane false, fun x => L.enter _ x, fun _ => L.lane_range⟩
  points p := Level.CompactPt.label_surjective _
  enter _ hb _ _ hx := (L.enter _ _).trans (A.lane_mixed _ hb hx)
  remove {χ p} hp {w H G} hw {ε} hε := by
    obtain ⟨g,hg,rfl⟩ := pad hw
    let δ := (ε / A.tape.mult) / 4
    have m : 0 < A.tape.mult := (A.proj_isTape L).tape.mult_pos
    have hd : 0 < δ := by unfold δ; positivity
    have he : A.tape.mult * (4 * δ) ≤ ε := by
      apply le_of_eq
      unfold δ
      field_simp
    obtain ⟨q,hq⟩ := exists_ne p
    obtain ⟨b⟩ := (A.proj_isTape L).build_board (A.used q) (A.used p) hq hp H hd
    exact ⟨b.F,b.le,b.E,b.pos,b.op g,fun _ hs => A.charts hs.trial b hd.le he hg⟩
  width hp _ hs _ hq _ _ hu _ _ hab hb _ _ hx := A.width hs (by simpa [hp]) hu hab hb hx
  rectangle hs _ x _ _ _ hab := hs.trial.rectangle x hab

private theorem done : HaveRemoval where
  removal A _ _ := A.cert

end Tower.Atlas

public theorem HaveRemoval.make
    [HaveTight]
    [WindowCore]
    [RectangleTheory]
    [HaveCanSpec]
    [HaveMixed]
    [ChamberGrade]
    [HaveTapeDepth]
    [TangentAPI]
    [TowerCompletionAPI]
    [ProductLawsAPI]
    [HaveAxisUnary]
    [HaveDiagLength]
    : HaveRemoval := by
  let : AJHorizontal := by constructor <;> infer_instance
  let : RemovalCore := by constructor <;> infer_instance
  exact Tower.Atlas.done

end OAI.NumberTheory.Langlands.FundamentalCurve
