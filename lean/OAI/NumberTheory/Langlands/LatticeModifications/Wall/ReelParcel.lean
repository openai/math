module

public import OAI.NumberTheory.Langlands.LatticeModifications.Courier
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Bookmark
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.DyeTrim

/-!
# A parcel across heights
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space Mint

namespace Reed

variable {R : Roster} {S : Shape R}

lemma over_map {r s : Reed S} (e : (s.level : ℕ∞) ≤ r.level)
    {f : r.Y ⟶ s.Y} (F : GD.Map r.act.gd s.act.gd f)
    (h : F.arr ≫ s.e.map.arr = r.e.map.arr ≫ (S.forgetMap e).arr) :
    ∃ g : r.Map s, g.eqv.map.arr = F.arr := by
  have ff := GD.sameObj (F := F.trans s.e.map)
    (F' := r.e.map.trans (S.forgetMap e)) h
  have actor {A : R.Alg} (a : r.act.gd.arr A) :
      (F.arr.app a).actor = Shape.Actor.lower e a.actor := by
    have w := congrArg Reframe.Arrow.actor (congrArg (·.app a) h)
    change Shape.Actor.lower le_rfl (F.arr.app a).actor =
      Shape.Actor.lower e (Shape.Actor.lower le_rfl a.actor) at w
    simpa only [Shape.Actor.lower_refl] using w
  have eqv : r.act.Equivariant s.act f := by
    refine ⟨e,fun _ => rfl,fun a x hx => ?_⟩
    exact (F.tgt ⟨x,a,hx⟩).symm.trans (s.act.act_congr (actor _) (F.src _))
  refine ⟨⟨_,eqv,fun x => congrArg (·.app x) ff⟩,?_⟩
  exact hom_ext fun _ a => Reframe.Arrow.ext (F.src a).symm (actor a).symm

end Reed

namespace Eon.Valid
open uBranch

variable {R : Roster} [ReelBase R]
  [ChowBM R.k] [Biv (Space R.k)] [TrayAPI R.p R.k R.n R.E]
  {S : Shape R} {a : ℕ} {q : Eon}
  {r : Eon} {b : ℕ} (lo : q.Valid S a) (hi : r.Valid S b)
  (le : q ≤ r) (i : R.I)

abbrev pathFall (lo : q.Valid S a) (hi : r.Valid S b)
    (le : q ≤ r) (i : R.I) :=
  uAtlas.lowerGD R.p R.k R.σ (hi.height i).room (lo.height i).room
    (m_le le) (S.throttle_mono (m_le le))

omit [ReelBase R] [ChowBM R.k] [Biv (Space R.k)] [TrayAPI R.p R.k R.n R.E] in
lemma pathFall_arr :
    (hi.pathMap i).arr ≫ (lo.pathFall hi le i).arr =
      (S.forgetMap (l_le le)).arr ≫ (lo.pathMap i).arr :=
  congrArg (· ≫ (S.slotMap _ i).arr)
    (S.cross_run_arr lo.fits hi.fits (m_le le) (l_le le))

abbrev Leg (lo : q.Valid S a) (hi : r.Valid S b) (i : R.I) :=
  (hi.reed i Unit).Map (lo.reed i Unit)

abbrev Delivers (g : lo.Leg hi i) :=
  ptMap g.f ⁻¹' lo.band i Unit ⊆ hi.band i Unit

variable {lo hi le i}

def deliver {g : lo.Leg hi i} (hg : lo.Delivers hi i g) :
    Node.Map (hi.node i Unit) (lo.node i Unit) :=
  ⟨_,g.eqv.map,hg⟩

variable {rider : Transfer (lo.height i) (hi.height i) (lo.pathFall hi le i)}

structure Parcel (v : rider.span.Valid) where
  leg : lo.Leg hi i
  sub : lo.Delivers hi i leg
  sealed : (deliver sub).trans (lo.tapper i) =
    (hi.tapper i).trans (Transfer.ferry v)

lemma parcel (v : rider.span.Valid) : Nonempty (Parcel v) := by
  let V := (hi.reed i Unit).e.map.trans (S.forgetMap (l_le le))
  let u := (hi.tapper i).trans (Transfer.ferry v)
  have h : u.map.arr ≫ ((lo.height i).tray R.p R.k R.σ Unit).map.arr =
      V.arr ≫ (lo.pathMap i).arr := by
    change ((hi.tap i Unit).arr ≫ (Transfer.ferry v).map.arr) ≫ _ = _
    rw [Category.assoc, Transfer.ferry_arr, ← Category.assoc, tap_arr]
    exact congrArg ((hi.reed i Unit).e.map.arr ≫ ·) (lo.pathFall_arr hi le i)
  obtain ⟨w,w_arr,w_tap⟩ := lo.lift_tapper i h
  obtain ⟨g,eg⟩ := Reed.over_map (l_le le) w.map w_arr
  have sub : lo.Delivers hi i g := by
    unfold Delivers
    rw [GD.sameObj eg]
    exact w.sub
  exact ⟨⟨g,sub,(show deliver sub = w from Node.by_arr eg) ▸ w_tap⟩⟩

lemma Parcel.pipe {v : rider.span.Valid} (p : Parcel v)
    {A : R.Alg} (z : (hi.reed i Unit).Y A) :
    (lo.pipe i Unit).app (p.leg.f.app z) =
      (Transfer.ferry v).f.app ((hi.pipe i Unit).app z) := by
  have eqn : p.leg.f ≫ lo.pipe i Unit = hi.pipe i Unit ≫ (Transfer.ferry v).f :=
    congrArg Node.Map.f p.sealed
  exact congrArg (·.app z) eqn

variable [ReelLegend R] [Orientation R.k] [MarkerOrientation R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [EAPI R.k] [ReelTap R]
  [BMLaws (Space R.k)] [CycleAPI R.k] [ReelTrim R] [Zariski S.auxiliary]
  [Transfer.Courier R.p R.k R.n R.E]

lemma Parcel.legend (h : rider.Comparison 1) (p : Parcel h.valid)
    (e : (S.profile i).Aux → ℕ) (x : S.Scroll i a) :
    (deliver p.sub).pull (lo.legend i e x) =
      hi.legend i e (x.post rider.put rfl) := by
  have t : lo.ground i (deliver p.sub) ≫ S.trimmings lo.fits = hi.decoration i :=
    hom_ext fun _ z => (congrArg (S.trimmings lo.fits).app (p.leg.base z)).trans
      (congrArg (fun f => ((Hom.app f z)))
        (congrArg (fun f => (hi.reed i Unit).base ≫ f ≫ prod.snd)
          (S.cross_run lo.fits hi.fits (m_le le) (l_le le)).symm))
  erw [lo.legend_trim _ _ (hi.decoration_steady i) t, hi.legend_power,
    ← lo.tapper_petal, ← Node.Map.pull_trans, p.sealed, Node.Map.pull_trans,
    Transfer.Courier.petal h, one_smul, hi.tapper_petal]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid
