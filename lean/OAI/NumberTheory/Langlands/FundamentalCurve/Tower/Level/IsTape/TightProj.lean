module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slot.TightLink
public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryPage
public import OAI.NumberTheory.Langlands.ObsBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.Page.PageKey

/-! Tight representations with a prime of travel. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
open Slot
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal
open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    {X Y : B.R.N} {w u : NNReal}
variable {q p : Nat.Primes} {f g : Profile L.K}

omit [B.R.NeutralTensor] in
lemma slot_comp (hq : q ∈ t.uses) {v : NNReal} (hu : w ≤ u) (hv : u ≤ v) :
    hl.rad q w u ≫ₐ hl.rad q u v = hl.rad q w v :=
  hl.tape.radT_trans hq w.property hu hv

omit [B.R.NeutralTensor] in
lemma slot_comm (hq : q ∈ t.uses) (hp : p ∈ t.uses) {u' v : NNReal}
    (hu : w ≤ u) (hu' : w ≤ u') (e : (u:ℝ) - w = v - u') :
    hl.rad q w u ≫ₐ hl.rad p u v = hl.rad p w u' ≫ₐ hl.rad q u' v :=
  hl.tape.radT_comm hq hp w.property hu hu' e

variable {P : RankPP B.R.N}

structure Skid (q : Nat.Primes) (σ : Obs L.unary.toRankPP P) : Prop where
  uses : q ∈ t.uses
  renders (f : Profile L.K) : (hl.page f).Renders f.mass σ.sp
  travels (f : Profile L.K) : (hl.page f).Travels f.mass σ.sp q

variable [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

lemma skid_id (hq : q ∈ t.uses) : hl.Skid q (Obs.id _) where
  uses := hq
  renders f := (hl.holds_page f).generated
  travels f := hl.travels_page f hq

lemma tight_kernel (f : Profile L.K) : hl.kernel f.tightWidth f = ⊥ := by
  have h := (hl.holds_page f).rk_K (w := f.tightWidth) le_rfl
  have h' : rk (hl.kernel f.tightWidth f) = 0 :=
    h.trans (by change _ * (f.mass - f.mass) = 0; simp)
  exact (eq_of_le_of_rk_ge bot_le (by simp [h'])).symm

lemma kernel_antitone (hf : f.mass ≤ w) (hg : g ≤ f) :
    hl.kernel w f ≤ hl.kernel w g := by
  let X := tUnit B.R.N
  have h := le_sup_left.trans (hl.page_restrict hg hf (⊥ : L.unary.pred X)).le
  rw [(hl.holds_page f).bot hf, (hl.holds_page g).bot ((Profile.mass_le_mass hg).trans hf)] at h
  let σ := Obs.id L.unary.toRankPP
  change σ.sp ((hl.page f).K w) ≤ σ.sp ((hl.page g).K w)
  rw [← Ledger.Page.den_unit, ← Ledger.Page.den_unit (a := hl.page g)]
  exact L.unary.toPP.map_mono _ h

namespace Skid
variable {hl} {σ : Obs L.unary.toRankPP P} (s : hl.Skid q σ)
include s

lemma pre_kernel (hf : f.mass ≤ w) (hu : w ≤ u) :
    P.pre (hl.rad q w u) (σ.sp (hl.kernel u f)) = σ.sp (hl.kernel w f) :=
  (s.travels f).pre_K (hl.holds_page f) hf hu

lemma covers (hf : f.mass ≤ w) :
    σ.sp (hl.kernel w f) ⊔ P.map (hl.rad q f.tightWidth w) ⊤ = ⊤ :=
  (s.travels f).fills_K (hl.holds_page f) le_rfl hf

lemma pre_tight (hf : f.mass ≤ w) :
    P.pre (hl.rad q f.tightWidth w) (σ.sp (hl.kernel w f)) = ⊥ := by
  rw [s.pre_kernel le_rfl hf, hl.tight_kernel, σ.sp_bot]

lemma link_arrow (hf : f.mass ≤ w) (a : Mor X (hl.wire w)) :
    IsArrow P.toRawPP (link P.toRawPP a (hl.rad q f.tightWidth w) (σ.sp (hl.kernel w f))) :=
  arrow_link _ _ (s.covers hf) (s.pre_tight hf)

lemma link_sp (hf : f.mass ≤ w) (a : Mor X (hl.wire w)) :
    σ.sp (link L.unary.toRawPP a (hl.rad q f.tightWidth w) (hl.kernel w f)) =
      link P.toRawPP a (hl.rad q f.tightWidth w) (σ.sp (hl.kernel w f)) :=
  link_obs σ ((hl.skid_id s.uses).link_arrow hf a) (s.link_arrow hf a)

lemma proj_sp (hf : f.mass ≤ w) :
    σ.sp (hl.proj q w f) =
      link P.toRawPP (aid _) (hl.rad q f.tightWidth w) (σ.sp (hl.kernel w f)) :=
  s.link_sp hf _

lemma endom_sp (p : Nat.Primes) (f : Profile L.K) (r : ℝ) :
    σ.sp (hl.endom q p f r) = link P.toRawPP
      (hl.rad p _ (f.tightWidth + r.toNNReal)) (hl.rad q _ _) (σ.sp (hl.kernel _ f)) := by
  have h : f.tightWidth ≤ f.tightWidth + r.toNNReal := le_self_add
  rw [endom, proj, ← link, graph_link, Mor.seq_aid]
  exact s.link_sp h _

lemma projected : hl.Projected q P.toRawPP σ.sp where
  proj_def hw := s.proj_sp hw
  proj_arrow hw := by rw [s.proj_sp hw]; exact s.link_arrow hw _
  proj_cancel hw := by
    rw [s.proj_sp hw, graph_link, Mor.seq_aid, link_cancel _ _ _ (s.pre_tight hw)]
  proj_travel {w u f} hw hu := by
    rw [s.proj_sp (hw.trans hu), s.proj_sp hw, graph_link, ← s.pre_kernel hw hu,
      ← link_post, hl.slot_comp s.uses (show f.tightWidth ≤ w from hw) hu]
    simp
  proj_rest {w f g} hw hg := by
    have e : g.mass ≤ f.tightWidth := Profile.mass_le_mass hg
    have e' : g.mass ≤ w := e.trans hw
    rw [rest, s.proj_sp hw, s.proj_sp e, s.proj_sp e']
    exact seq_link (s.link_arrow hw _) (s.link_arrow e _) (s.link_arrow e' _)
      (aid _) (hl.rad q _ _)
      (by rw [P.toPP.pre_aid]; exact σ.mono (hl.kernel_antitone hw hg))
      (s.pre_kernel e hw).ge (by simp) (hl.slot_comp s.uses e hw) (by simp)
  endom_arrow {_} _ f {r} _ := by
    rw [s.endom_sp]
    have e : f.tightWidth ≤ f.tightWidth + r.toNNReal := le_self_add
    exact s.link_arrow e _
  proj_endom {p} hp {w u f} hw {r} hr eu := by
    let v := f.tightWidth + r.toNNReal
    have ht : f.tightWidth ≤ w := hw
    have hv : f.tightWidth ≤ v := le_self_add
    have hu : w ≤ u := NNReal.coe_le_coe.mp (by rw [eu]; exact le_add_of_nonneg_right hr)
    have hv' : v ≤ u := NNReal.coe_le_coe.mp (by
      rw [NNReal.coe_add, Real.coe_toNNReal r hr, eu]; exact add_le_add_left hw r)
    rw [s.proj_sp hw, s.endom_sp, s.proj_sp (hw.trans hu), graph_link]
    refine seq_link (s.link_arrow hw _) (s.link_arrow hv _) (s.link_arrow (hw.trans hu) _)
      (hl.rad p _ _) (hl.rad q _ _) ?_ (s.pre_kernel hv hv').ge (by simp)
      (hl.slot_comp s.uses hv hv') (hl.slot_comm s.uses hp ht hv ?_)
    · exact (σ.mono ((hl.skid_id hp).pre_kernel hw hu).ge).trans (σ.sp_pre_le ..)
    · rw [eu, NNReal.coe_add, Real.coe_toNNReal r hr]; ring
  generated {w f} hw {_ _ _} hx hk := s.renders f hw hx.2 hk
  restrict_jet {w f g} hw hg {X} x := by
    have h := Ledger.Page.cross_den (w := w) (X := X) σ σ (hl.holds_page f) (hl.holds_page g)
      (s.renders f) (s.renders g) (s.travels f) (s.travels g) (fun _ _ => rfl)
    refine (h ?_ hw ((Profile.mass_le_mass hg).trans hw) x).symm
    exact ((eventually_ge_atTop w).mono fun u hu => σ.mono
      (L.unary.ten.lcyl_mono X (hl.kernel_antitone (hw.trans hu) hg))).frequently
  pre_jet hw hu _ x := s.travels _ hw hu x
  carry_jet hp _ _ _ hw hu _ x := σ.inc _ ((hl.holds_page _).carry hw hu hp x)

end Skid
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
