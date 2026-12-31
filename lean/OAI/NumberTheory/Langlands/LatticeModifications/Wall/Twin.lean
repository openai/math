module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Polaris
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Key
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dispatch

/-!
# Two full badges at the same pole
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


open uBranch isoJet
section
variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
    {A : CommAlgCat.{0} k}

lemma twin_move {d d' : dataSpace p k σ w ⊤ ⊤ A} {x b y c}
    (h : Witness d x b) (h' : Witness d' y c) (e : d.2.1 = d'.2.1)
    {l : ℕ∞} (r : uAtlas.Room w ⊤ l) (s) :
    uAtlas.move r (ofGauge l d.1.base (y⁻¹ * x)) d.1 s = d'.1 := by
  have t : (tgt ..).app (ofGauge l d.1.base (y⁻¹ * x)) = d'.1.base := by
    rw [tgt_ofGauge, Gr.Ac.mul_act, ←h.endpoint,e,h'.endpoint,Gr.Ac.inv_act]

  refine returnLeg.Point.ext ((uAtlas.base_move ..).trans t) ?_ ?_
  · rw [uAtlas.path_move_ofGauge _ _ _ rfl,(ghostGauge.isHom_F ..).mul,(ghostGauge.isHom_F ..).inv,
      Gr.Ac.mul_act]
    change (chain.ghostAc ..).act (fx σ y)⁻¹ ((chain.ghostAc ..).act (fx σ x) _) = _
    rw [← h.path,e,h'.path,Gr.Ac.inv_act]
  · rw [uAtlas.clutch_move_ofGauge _ _ _ rfl h.clutch,t,h'.clutch,
        (ghostGauge.isHom_F ..).mul,(ghostGauge.isHom_F ..).inv]
    change ofGauge _ _ (((fx σ y)⁻¹ * fx σ x * b) * _) = _
    rw [mul_assoc (fx σ y)⁻¹,← h.exact_mark,mul_inv_rev,inv_inv,mul_assoc, mul_inv_cancel_left]
    rw [inv_mul_eq_iff_eq_mul.mpr h'.exact_mark]
end

open Shape
namespace Badge
variable {R : Roster} {S : Shape R} {A : R.Alg} [PerfectRing A R.p]
    (b c : Badge S A)

def ratio (l : ℕ∞) : (R.taxi l).arr A :=
  fun i => ofGauge l (latSpace.std _ _ _ _) ((ghostGauge.rat (c.g i))⁻¹ * ghostGauge.rat (b.g i))

lemma ratio_src :
    (R.taxi _).src.app (b.ratio c (S.throttle ⊤)) =
      (S.foot _).app ((S.run S.fits_max).app b.data) := by
  rw [run_foot_app]
  exact funext fun _ => src_ofGauge ..

private lemma twin_slot (e : b.pole = c.pole) (i : R.I) (s) :
    uAtlas.move (S.room ⊤ i) (b.ratio c _ i) (S.fileSlot b.data i) s =
      S.fileSlot c.data i := by
  let d := (b.mark i).ticket
  let d' := (c.mark i).ticket
  have ad : d.1.1 = S.fileSlot b.data i := (b.mark i).atlas_ticket
  have e : d.1.2.1 = d'.1.2.1 := congrArg (fun z => z.1 i) e
  have g : ofGauge (S.throttle ⊤) d.1.1.base
      (((fullMarker ..).app d')⁻¹ * (fullMarker ..).app d) = b.ratio c _ i := by
    rw [ad,fileSlot_base,(b.mark i).marker_ticket,(c.mark i).marker_ticket]; rfl
  have t := twin_move (full_witness d) (full_witness d') e (S.room ⊤ i) (src_ofGauge ..)
  refine Eq.trans ?_ (t.trans (c.mark i).atlas_ticket)
  congr
  · exact g.symm
  · exact ad.symm

lemma twin_steer (e : b.pole = c.pole) :
    (S.steer ⊤).act _ _ (ratio_src b c) = (S.run S.fits_max).app c.data :=
  Prod.ext (funext fun i => b.twin_slot c e i (congrFun (ratio_src b c) i)) (show b.pole.2 = c.pole.2 from congrArg Prod.snd e)

variable {b c} (e : b.pole = c.pole)

def pair : (S.curb S.fits_max).arr A :=
  ⟨b.data,c.data,
    ⟨(S.bridge S.fits_max).app b.data,(S.bridge S.fits_max).app c.data,
      ⟨(_, _),ratio_src b c⟩, ⟨rfl,b.twin_steer c e⟩⟩,⟨rfl,rfl⟩⟩

private lemma buzz_read (a : (S.gd ⊤).arr A) (i) :
    (isoJet.fullGauge ..).app (buzzer (by simp) a i) =
    ghostGauge.rat (Actor.close i a.actor) := by
  obtain ⟨r,er⟩ := Race.token_surj (by simp) a.actor a.fits
  rw [buzzer_eq _ _ r er,signal_top_token,fullGauge_ofGauge,er]

variable [S.Tidy]

def coupler : (S.gd ⊤).arr A :=
  (S.key S.fits_max).arr.app (pair e)

lemma buzz_coupler :
    buzzer (by simp) (coupler e) = b.ratio c ⊤ :=
  (congrArg (·.app (pair e)) (key_buzzer S.fits_max)).trans
    (funext fun _ => lower_ofGauge _ _ S.le_throttle)

set_option backward.isDefEq.respectTransparency.types false in
lemma act_coupler :
    b.act _ (coupler e).fits = c := by
  apply Badge.ext
  · have sl : (coupler e).src = b.data :=
      ((S.key _).src (pair e)).trans (forget_refl _)
    rw [act_data,←sl]
    exact ((S.key _).tgt (pair e)).trans (forget_refl _)
  · funext i
    apply ghostGauge.rat_injective
    rw [act_g,map_mul,map_inv,← buzz_read,buzz_coupler,ratio,fullGauge_ofGauge]
    group

omit [S.Tidy] [PerfectRing A R.p] in
private lemma curb_ext {m l : ℕ∞} {h : S.Fits m l} {u v : (S.curb h).arr A}
    (l : u.left = v.left) (r : u.right = v.right)
    (g : (S.wire h).arr.app u = (S.wire h).arr.app v) : u = v :=
  GD.Restrict.Arrow.ext l r
    (S.street_ext ((u.edge.src.trans (congrArg _ l)).trans v.edge.src.symm) g)

lemma low_coupler {m l : ℕ∞} (h : S.Fits m l) (same : b.low l = c.low l)
    (nearby : b.ratio c (S.throttle m) = (R.taxi _).id.app (R.standard.app ())) :
    Actor.lower (m:=m) le_top (coupler e).actor = 1 := by
  let hc := curbLower h S.fits_max le_top le_top
  have hu : (S.wire h).arr.app (hc.arr.app (pair e)) = b.ratio c _ := by
    change (S.horn m).app ((S.lowerTrimMap le_top).arr.app (pair e).val) = _
    rw [lowerTrim_horn]
    exact funext fun _ => lower_ofGauge _ _ _
  have he : hc.arr.app (pair e) = (S.curb h).id.app (b.low l) := by
    refine curb_ext rfl same.symm ?_
    rw [hu,nearby,GD.Map.map_id]
    exact congrArg _ (run_foot_app h _).symm

  have q := congrArg (·.app (pair e)) (cross_key h S.fits_max le_top le_top)
  change (S.key h).arr.app (hc.arr.app (pair e)) = _ at q
  rw [he,GD.Map.map_id] at q
  exact congrArg (fun a => a.actor) q.symm

variable (b c)

omit [S.Tidy] in
lemma pole_act (a : S.Actor ⊤ A) (h : a.Fits 0) :
    (b.act a h).pole = b.pole := by
  obtain ⟨n,hn⟩ := S.exists_poleBound b.pole
  have s : S.Safe ⊤ ⊤ (S.coreIncl n) :=
    ⟨n,.top,fun _ z i => (z.1 i).2⟩
  have u := b.seals_stamper (t:=⊤) (h:=S.fits_max) _ hn.coreIncl_lift.symm
  erw [(u.act s a h).pole,target_deliver,← u.pole]

lemma pole_eq_iff :
    b.pole = c.pole ↔ ∃ a h, c = b.act a h := by
  constructor
  · intro e
    exact ⟨_,_,(act_coupler e).symm⟩
  · rintro ⟨a,h,rfl⟩
    exact (pole_act ..).symm

lemma mem_stabilizer (j : R.JAll) :
    j ∈ b.stabilizer ↔ (S.translatePole j).app b.pole = b.pole := by
  rw [←pole_smul,eq_comm,pole_eq_iff]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge
