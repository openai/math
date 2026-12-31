module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.PriorKit.PriorShift
import OAI.NumberTheory.Langlands.FundamentalCurve.Slot.RelayRule
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-! Naturality. Put the two shifts in common width and compare. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.PriorKit
open Slot
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal
open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} {hl : L.IsTape l} (k : PriorKit hl)
    {X Y : B.R.N} {w u : NNReal}
variable {q p : Nat.Primes} {f g : Profile L.K}

variable [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

variable {F G : Profile L.K}

private lemma leg (hg : g ≤ G) (hw : G.mass ≤ w) (hp : p ∈ t.uses) :
    k.shift q F G ≤ L.unary.pre (bip.map
      ((hl.rad q F.tightWidth G.tightWidth ≫ₐ hl.rad p G.tightWidth w) ▷ₐ k.E)
      (hl.rad p G.tightWidth w ▷ₐ k.E))
        (k.relation w (aid _) g) := by
  apply relay_move _ _ _ (hl.rad p G.tightWidth w ▷ₐ k.Z)
  · rw [← tMap_seq, ← tMap_seq, Mor.seq_aid, Mor.seq_aid, Mor.aid_seq]
  · rw [← tMap_seq, ← tMap_seq, Mor.seq_aid, Mor.seq_aid, Mor.aid_seq, Mor.aid_seq]
  · exact L.unary.ten.lcyl_nat ..
  · exact L.unary.ten.lcyl_nat ..
  · exact hl.backside_sends (show G.mass ≤ G.tightWidth from le_rfl) hw hp hg _

/-- Projection to `f` from an arbitrary map `a` to width `w`. -/
private def down (hl : L.IsTape l) (q : Nat.Primes) (f : Profile L.K) (w : NNReal)
    (a : Mor X (hl.wire w)) :=
  link L.unary.toRawPP a (hl.rad q f.tightWidth w) (hl.kernel w f)

private lemma down_post (hq : q ∈ t.uses) (hf : f.mass ≤ w) (hu : w ≤ u)
    (a : Mor X (hl.wire w)) :
    down hl q f u (a ≫ₐ hl.rad q w u) = down hl q f w a := by
  rw [down, ← hl.slot_comp hq (show f.tightWidth ≤ w from hf) hu, link_post]
  have e : L.unary.pre _ _ = hl.kernel w f :=
    (hl.skid_id hq).pre_kernel hf hu
  rw [show L.unary.pre (hl.rad q w u) (hl.kernel u f) = _ from e]
  rfl

private lemma leg_arrow (hq : q ∈ t.uses) (hf : f.mass ≤ w) (a : Mor X (hl.wire w)) :
    IsArrow L.unary.toRawPP
      (link L.unary.toRawPP (a ▷ₐ k.E) (hl.rad q f.tightWidth w ▷ₐ k.E)
        (L.unary.ten.cyl k.E (hl.kernel w f))) := by
  have s := hl.skid_id hq
  have h : Split L.unary.toRawPP (hl.rad q f.tightWidth w) (hl.kernel w f) :=
    ⟨s.pre_tight hf, s.covers hf⟩
  exact arrow_link _ _ (h.cyl _ _).fills (h.cyl _ _).ker

private lemma commute (h : k.Fits f g) (hg : g ≤ G) (hw : G.mass ≤ w)
    (hq : q ∈ t.uses) (hp : p ∈ t.uses) :
    L.unary.seq (k.shift q F G)
      (relR L.unary (down hl q g w (hl.rad p G.tightWidth w)) k.E) =
    L.unary.seq (relR L.unary (down hl q f w
      (hl.rad q F.tightWidth G.tightWidth ≫ₐ hl.rad p G.tightWidth w)) k.E)
      (k.shift q f g) := by
  have hg' := (Profile.mass_le_mass hg).trans hw
  have hf : f.tightWidth ≤ g.tightWidth := Profile.mass_le_mass h.le
  simp only [down, relR_link]
  apply square (k.arrow ..) (k.arrow ..)
    (k.leg_arrow hq (hf.trans hg') _) (k.leg_arrow hq hg' _) (k.relation w (aid _) g)
  · exact descends h hg' _ _ (L.unary.map_aid _).le
  · exact k.leg hg hw hp
  · rw [← hl.slot_comp hq hf hg']
    exact k.leg le_rfl hg' hq

private lemma down_rest (hq : q ∈ t.uses) (hf : f ≤ F) (hw : F.mass ≤ w) :
    down hl q f w (hl.rad q F.tightWidth w) = hl.rest q F f := by
  have h := down_post (hl := hl) hq (show f.mass ≤ F.tightWidth from Profile.mass_le_mass hf)
    hw (aid _)
  rw [Mor.aid_seq] at h
  exact h

public lemma comm_rest (h : k.Fits f g) (hFG : F ≤ G) (hf : f ≤ F) (hg : g ≤ G)
    (hq : q ∈ t.uses) :
    L.unary.seq (k.shift q F G) (relR L.unary (hl.rest q G g) k.E) =
      L.unary.seq (relR L.unary (hl.rest q F f) k.E) (k.shift q f g) := by
  have e : F.tightWidth ≤ G.tightWidth := Profile.mass_le_mass hFG
  have H := k.commute (F := F) (w := G.tightWidth) h hg le_rfl hq hq
  rwa [hl.slot_comp hq e le_rfl, down_rest hq hf e, down_rest hq hg le_rfl] at H

omit [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K] in
private lemma down_endom (q p : Nat.Primes) (f : Profile L.K) (s : ℝ) :
    down hl q f (f.tightWidth + s.toNNReal) (hl.rad p f.tightWidth _) =
      hl.endom q p f s := by
  rw [endom, proj, ← link, graph_link, Mor.seq_aid]
  rfl

public lemma comm_endom (h : k.Fits f g)
    (hq : q ∈ t.uses) (hp : p ∈ t.uses) (s : ℝ) :
    L.unary.seq (k.shift q f g) (relR L.unary (hl.endom q p g s) k.E) =
      L.unary.seq (relR L.unary (hl.endom q p f s) k.E) (k.shift q f g) := by
  have e : f.tightWidth ≤ g.tightWidth := Profile.mass_le_mass h.le
  have ef : f.tightWidth ≤ f.tightWidth + s.toNNReal := le_self_add
  have eg : g.tightWidth ≤ g.tightWidth + s.toNNReal := le_self_add
  have H := k.commute (F := f) h le_rfl eg hq hp
  rw [down_endom,
      hl.slot_comm hq hp e ef (by rw [NNReal.coe_add, NNReal.coe_add]; ring),
      down_post hq ef (add_le_add e le_rfl), down_endom] at H
  exact H

omit [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K] in
private lemma range_le (R : L.unary.pred (bip X Y)) :
    L.unary.ran R ≤ L.unary.image R ⊤ := by simp [pp_chase]

public lemma lands (h : k.Fits f g) (hf : f.mass = 0) (hg : g ≤ G) (F : Profile L.K)
    (q : Nat.Primes) :
    L.unary.ran (k.shift q F G) ≤ L.unary.ten.cyl k.E (L.unary.ker (hl.rest q G g)) := by
  have hg' : g.mass ≤ G.tightWidth := Profile.mass_le_mass hg
  have hf' := (Profile.mass_le_mass h.le).trans hg'
  have hz : hl.kernel G.tightWidth f = ⊤ := by
    apply eq_of_le_of_rk_ge le_top
    change L.unary.mass (hl.ledger.T _) ≤ rk ((hl.page _).K _)
    rw [hl.ledgerOK.mass, (hl.holds_page _).rk_K hf', hf, sub_zero]
  refine (range_le _).trans ?_
  rw [rest, proj, ← link, ker_link, L.unary.pre_aid, ← L.unary.ten.cyl_top]
  apply rule L.unary k.compl (y := hl.kernel G.tightWidth f) (by rw [hz]; exact le_top)
  have e : hl.backside G.tightWidth G k.K ≤ hl.backside G.tightWidth g k.K :=
    L.unary.map_mono _ (le_sup_left.trans
      (hl.page_restrict hg (show G.mass ≤ G.tightWidth from le_rfl) k.K).le)
  apply (L.unary.pre_mono _ (sup_le e (h.rect hg'))).trans
  rw [← hl.backside_pre hg', k.split.ker, hl.backside_bot hg']

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.PriorKit
