module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.Access
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongIso
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedRecognition
import OAI.NumberTheory.Langlands.ResolutionLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.IntervalBundle
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
import OAI.NumberTheory.Langlands.WireSys.Emb.Factor

/-! Access proof by lifting the axis placement and the ambient realization
from cuts, using recognition and lifting (additional inputs in
`AccessKit`). -/

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

open ArithmeticIntersections Arith FundamentalCurve Tower Vertical
open scoped Ac

public class AccessKit : Prop where
  unary {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
      [SecondCountableTopology T.K] (L : T.Level) :
    (H L).Good false
  incl {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
      [SecondCountableTopology T.K] (L : T.Level) :
    L.D.sub ≤ T.D.sub
  generates {B : Base} [B.R.NeutralTensor] {T : Tower B} {D : Family T} (d : D.Good)
      {J : Type} [Finite J] (y : J) (L : T.Level) : (V D y L).F.FormGenerates false

section tools
variable {R S : Arith} {W : Ac.{0}} [Tensor W] {F : TFun W R.B} {G : TFun W S.B}

private theorem same [BasedUniqueAPI] (gen : F.FormGenerates false)
    (a b : BasedMap F G) (cut : ∀ ⦃X⦄ (p : (F.bundle X).Cut), a.cut p = b.cut p) :
    Nonempty (a.Iso b.toBasedTMap) ∧ (a.Strong → b.Strong) := by
  obtain ⟨i⟩ := (BasedTMap.nonempty_iso_iff _ _ gen (by simp) (by simp)).mpr cut
  exact ⟨⟨i⟩,(MapIso.strong_iff i.toIso).mp⟩

theorem neutral_of_epi {X Y : S.C} (h : NeutralObj X) {p : Mor X Y} (hp : p.Epic)
    (d : S.deg Y = 0) : NeutralObj Y := by
  refine ⟨d, fun U => ?_⟩
  have hk : S.deg p.ker.obj = 0 := by
    simpa [d,h.deg] using (S.deg_exact ⟨p.ker.short.monic, p.exact_ker,hp⟩).symm
  simpa [S.deg_pull_of_epic hp, hk] using h.nonpos (p.pull U)

theorem idle_neutral (gen : F.FormGenerates false) (tar : ∀ X, (G.bundle X).Neutral)
    (f : BasedTMap F G) (zero : ∀ X, S.deg (f.c X) = 0)
    (Z : R.C) : NeutralObj (f.c Z) := by
  obtain ⟨A,q,hA,hq⟩ := R.cover' Z
  have : IsBundle A := ⟨hA⟩
  obtain ⟨X,h⟩ := gen.interval (Bundle.of A).form
  obtain ⟨C,i,p,hi,hp⟩ := (Bundle.interval_iff _ (Bundle.of A)).mp h
  have nt := (tar X).obj.of_iso (f.ciso X)
  exact neutral_of_epi
    (nt.of_monic (f.exactC.map_monic hi.monic) (zero _))
    (f.exactC.map_epic (hp.seq hq)) (zero _)

theorem idle_clear [R.IsDense] [S.Coherent] (gen : F.FormGenerates false)
    (tar : ∀ X, (G.bundle X).Neutral)
    (f : BasedTMap F G) (rank : ∀ X, S.rank (f.g X) = R.rank X)
    (zero : ∀ X, S.deg (f.c X) = 0) :
    (∀ Z, NeutralObj (f.c Z)) ∧ ∀ A p, (f.bundle A).Clear (f.g.sub p) := by
  have h := idle_neutral gen tar f zero
  refine ⟨h, fun A p => ?_⟩
  have n : (f.bundle A).Neutral := Bundle.neutral_iff.mpr (h _)
  apply (n.nonpos _).antisymm
  have s := AF.scales_one_iff.mpr ⟨f.exactG,rank⟩
  have iso : Isometry (f.g.sub (X := A.gen)) := Isometry.of_dist_eq fun p q => by
    rw [Sb.dist_eq, Sb.dist_eq, s.sbDist_eq]
  apply ((Coherent.usc _).comp iso.continuous).frequently
  apply (mem_closure_iff_frequently.mp (A.dense p)).mono
  rintro _ ⟨U,rfl⟩
  erw [Function.comp_apply, ← f.fiber_sub]
  refine le_trans ?_ ((f.bundle A).deg_le_d_fiber _)
  rw [S.deg_iso (f.exactC.leftExact.objComp_isIso _).iso.symm, zero]
  simp

end tools

variable [AccessKit]
  {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
  {D : Family T}
  {J : Type} [Finite J] {y : J} {L : T.Level}

open WireSys AccessKit

section entrance
variable [T.ProductLaws] (d : D.Good) (L : T.Level) (j : J)
include d

set_option backward.isDefEq.respectTransparency.types false in
/-- Axis placement of unary *generic* system. -/
theorem entry :
    ∃ α : ((H L).R.wireOver (H L).F).Emb ((V D y L).R.wireOver (V D y L).F),
      ∀ ⦃X⦄ (p : L.D.sub.sys.pred X),
        (V D y L).see (α ((H L).cut p)) = T.enter j p.val := by
  let k : L.D.sub.sys.Emb T.unary :=
    T.D.sub.lift L.D.sub.incl (fun p => incl L (L.D.sub.incl_mem p))
  let i := (T.axis j).comp k
  have h : i.range ≤ (V D y L).emb.range := by
    apply Emb.range_le_iff.mpr
    intro X p
    apply ((d.scene y L .bare).good.shows _).mpr
    refine T.mem_stages.mpr fun x => ?_
    by_cases hx : x = j
    · subst x
      exact (T.axis_stage j L (k p)).mpr p.property
    exact T.const_le_stage _ _ (T.axis_const hx (k p))
  refine ⟨(i.liftThrough _ h).comp ((H L).emb.inv (unary L).full), ?_⟩
  intro X p
  rw [Screen.see, ArithModel.cut, Emb.comp_app, Emb.inv_app, Emb.app_liftThrough,
    T.enter_of_mem _ (incl L p.property)]
  rfl

theorem active [BasedLiftAPI false] :
    ∃ f : BasedMap (H L).F (V D y L).F, Entrance y f.toBasedTMap := by
  obtain ⟨α,hα⟩ := entry (y := y) d L y
  refine (BasedLiftAPI.map _ _ α (unary L).generates (by simp) ?_).imp fun f hf X p =>
    (congrArg _ (hf _)).trans (hα p)
  intro X p _
  obtain ⟨p,rfl⟩ := (unary L).full p
  erw [(d.scene y L .bare).good.degree, hα, T.enter_of_mem _ (incl L p.property), T.d_axis,
    ← BasedMap.d_cut (H L).realize (unary L).cutExact, (unary L).realize_cut]
  rfl

theorem inactive [BasedTestAPI] [BasedLiftAPI false] (hj : y ≠ j) :
    ∃ f : BasedTMap (H L).F (V D y L).F,
      Entrance j f ∧
      (∀ X, (V D y L).R.rank (f.g X) = (H L).R.rank X) ∧
      (∀ X, NeutralObj (f.c X)) ∧
      ∀ A p, (f.bundle A).Clear (f.g.sub p) := by
  obtain ⟨α,hα⟩ := entry (y := y) d L j
  have hd : CutAffine _ _ α.toHom 0 0 := by
    intro X p _
    obtain ⟨p,rfl⟩ := (unary L).full p
    rw [(d.scene y L .bare).good.degree, hα, T.enter_of_mem _ (incl L p.property),
      zero_mul, zero_mul, add_zero, EReal.coe_zero]
    exact T.d_eq_zero.mpr (T.axis_const hj _)
  obtain ⟨f,hf,hz⟩ := BasedLiftAPI.tensor _ _ α.toHom (unary L).generates (by simp) hd α.compat
  have t : f.ScalesRank 1 := BasedTestAPI.scales_rank _ (unary L).generates.generic (by
    intro X p
    rw [hf p, one_mul]
    exact α.rk_app p)
  have hr := fun X => (t X).trans (one_mul _)
  have := (d.scene y L .bare).good.coherent
  have := (unary L).dense
  exact ⟨f,fun X p => (congrArg _ (hf _)).trans (hα p), hr, idle_clear (unary L).generates
    (fun X => ((d.scene y L .bare).good.seat.neutral _).of_iso
      ((V D y L).seat.ciso X).symm) f hr (fun X => by rw [hz X,zero_mul,zero_mul,add_zero])⟩

end entrance

variable {e : T.Active y} [e.Valid]

local notation "L'" => L.map e.base e.m

variable (d : D.Good)

include d in
theorem exit_exists [BasedLiftAPI false] [ActiveAPI] :
    ∃ g : BasedMap (V D y L).F (e.neutral.seq (H L').F), Exit e g := by
  have : (T.map e.base e.m).Valid := e.tower_valid
  let m := (H L').realize.restrict e.neutral
  let i := (embOverToEmb e.neutralEmb).comp (V D y L).emb
  have h : i.range ≤ m.emb.range := by
    apply Emb.range_le_iff.mpr
    intro X p
    have hp : (L').D.sub.mem (e.onWire ((V D y L).see p)) := (e.stage L _).mpr
      (T.mem_stages.mp (((d.scene y L .bare).good.shows _).mp ⟨p,rfl⟩) y)
    exact ⟨(H L').cut ⟨_,hp⟩, (unary L').realize_cut ⟨_,hp⟩⟩
  let α := i.liftThrough _ h
  refine (BasedLiftAPI.map _ _ α (generates d y L) (by simp) ?_).imp fun g hg X p => ?_
  · intro X p _
    rw [← BasedMap.d_cut m (unary L').cutExact]
    change (e.F.bundle X).d (m.emb (α p)) = _
    rw [show m.emb (α p) = e.cut ((V D y L).see p) from i.app_liftThrough _ h p,
      e.d_cut, (d.scene y L .bare).good.degree]
  · rw [hg p]
    exact i.app_liftThrough _ h p

variable {f : BasedMap (H L).F (V D y L).F}
  {g : BasedMap (V D y L).F (e.neutral.seq (H (L.map e.base e.m)).F)}

theorem tap (hf : Entrance y f.toBasedTMap) (hg : Exit e g)
    {X} (p : L.D.sub.sys.pred X) :
    (H L').realize.cut ((f.seq g).cut ((H L).cut p)) = e.strong.wireEmb p.val := by
  rw [BasedMap.seq_toBasedTMap, BasedTMap.seq_toBasedAddMap, BasedAddMap.seq_cut,
    hg, hf, T.enter_of_mem _ (incl L p.property), e.strong.wireEmb_app]
  exact e.axis _

theorem run_strong [BasedUniqueAPI] (hf : Entrance y f.toBasedTMap) (hg : Exit e g) :
    Nonempty (((H L).realize.seq e.strong.neutralBased).Iso (run e f g).toBasedTMap) ∧
      (run e f g).Strong := by
  let i := (H L).realize.seq e.strong.neutralBased
  have eq : ∀ ⦃X⦄ (p : ((H L).bundle X).Cut), i.cut p = (run e f g).cut p := by
    intro X p
    obtain ⟨p,rfl⟩ := (unary L).full p
    simp only [i, run, BasedMap.seq_toBasedTMap, BasedTMap.seq_toBasedAddMap, BasedAddMap.seq_cut,
      (unary L).realize_cut]
    simpa only [BasedMap.seq_toBasedTMap, BasedTMap.seq_toBasedAddMap, BasedAddMap.seq_cut] using!
      (tap hf hg p).symm
  obtain ⟨s,t⟩ := same (unary L).generates _ _ eq
  exact ⟨s,t ((unary L).strong.seq e.strong)⟩

variable [ActiveAPI] [BasedUniqueAPI] [BasedLiftAPI false]
include d

theorem target : ActiveTarget D L e where
  valid := e.tower_valid
  exit := exit_exists d
  tap := tap
  compare hf hg := (run_strong hf hg).1
  strong {g} hg δ _ := by
    have : (T.map e.base e.m).Valid := e.tower_valid
    obtain ⟨r,hr⟩ := (d.scene y L .bare).witness δ
    refine (Map.strong_seq_iff _ _ (unary L').strong).mp ?_
    have eq : ∀ ⦃X⦄ (p : ((V D y L).bundle X).Cut), r.cut p = (out e g).cut p := by
      intro X p
      rw [hr.cut, out_cut, hg]
    exact (same (generates d y L) _ _ eq).2 hr.strong

public theorem access [BasedTestAPI] (surface : SurfaceTheorem T) : Access D := by
  intro J _ y L
  refine ⟨generates d y L, ?_, fun j => inactive d L j, fun _ _ => target d⟩
  obtain ⟨f,hf⟩ := active (y := y) d L
  obtain ⟨e,δ,ve,vδ⟩ := surface.2 y
  have t := target (L := L) (e := e) d
  have : (T.map e.base e.m).Valid := t.valid
  obtain ⟨g,hg⟩ := t.exit
  exact ⟨f,hf,(Map.strong_seq_iff _ _ ((t.strong hg δ).seq (unary (L.map e.base e.m)).strong)).mp
    (run_strong hf hg).2⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Roof
