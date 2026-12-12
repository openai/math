module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.SimultaneousGeodesics
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Representatives
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Act
import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Metric

/-!
# Simultaneous products

Reusing OperatorBounds (including the key formulas in Cord), LatticeAction,
and Circuit geometry. For extending tensoring by a fixed
generator to the StrictComponent adapt the extension argument in
OperatorBounds Bond. ShiftedLattice product formula snippets (including
`call_equal_scale`) adapted from FlagTests Stereo.
See sources/there for credits as well.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel
open ShiftedLattice Presentation Circuit

variable {ι : Type}

private lemma call_equal_scale [Hot] {C : PriceSystem ι} {d e : Bulk ι} {X : Frame ι}
    (h : d = e) (p : C.Fits d e) (x y : AmbientLattice C d X) :
    call (x.rescale p) (y.rescale p) = call x y := by
  cases h; rw [AmbientLattice.rescale_self,AmbientLattice.rescale_self]

public lemma Scroll.CompatibleFactors.call_pack [Hot] (C : PriceSystem ι) {X Y : Reg ι}
    {p q : Scroll C.mood X.bulk X} {g : Scroll C.mood Y.bulk Y}
    (h : p.CompatibleFactors g) (k : q.CompatibleFactors g) :
    call ((p.pack g).lat C) ((q.pack g).lat C) = call (p.lat C) (q.lat C) := by
  rw [Scroll.pack, Scroll.pack, Scroll.lat_rescale, Scroll.lat_rescale,
    call_equal_scale (Reg.bulk_prod _ _).symm]
  exact Scroll.CompatibleFactors.call_prod C h k

namespace CentroidCosts
namespace Joint

variable [OperatorBounds] (C : PriceSystem ι) (X Y : Safe C.mood)

private lemma change (g : Twist X Y) : Change C X Y g where
  formula x := by
    have cast {d e : Bulk ι} (eq : d = e) (z : AmbientLattice C d (onFrame X)) (h) :
        z.rescale h = eq ▸ z := by
      cases eq
      exact AmbientLattice.rescale_self ..
    rw [Twist.move, cast g.bulk_eq]
    rfl
  ident := Twist.move_ident C
  seq := Twist.move_seq C g
  inverse := ⟨Twist.move_inv_move C g, Twist.move_move_inv C g⟩
  valid σ x := ⟨fun h => by simpa using h.move g.inv, fun h => h.move g⟩
  order := Twist.move_le_move C g
  shifts := Twist.move_shift C g
  calls x y := funext (Twist.call_move C g x y)
  vols := Twist.vol_sub_move C g
  same := Twist.same_move C g
  maps_component := ⟨fun h _ => h.apply, fun k => k _ (Same.refl _)⟩
  act h _ := ⟨h.inv, Twist.val_act C g h, Twist.isometry_act g h,
    fun _ => ⟨_,g.act_act_inv h _⟩⟩

private lemma system : System C where
  coherent := inferInstance
  market := inferInstance
  rig := inferInstance
  anchor := Hall.base_eq C
  run_act g := ⟨g.active C, fun _ => (AdmissibleGate.act_hall ..).symm⟩
  active_prod g g' h h' := ⟨h.par h',Twist.act_par g g' h h'⟩

private lemma product : Product C X Y where
  good _ _ hp hq x y hx hy := ⟨hp.pack hq, Hall.val_pack x y hp hq hx hy⟩
  actual _ _ x y hx hy := Hall.val_pack_of_briq x y hx hy
  bounded x y := by
    rintro ⟨gx, r, hr⟩ ⟨gy, s, hs⟩
    change Strip x (hallO C X) _ at hr
    change Strip y (hallO C Y) _ at hs
    refine ⟨Hall.good_pack x y gx gy, r+s, ?_⟩
    change Strip (x ⊠ y) (hallO C _) _
    rw [Hall.hallO_pair]
    exact LatticeAction.strip_pack hr hs
  left x x' y := ⟨dist_pack_right .., LatticeAction.call_pack_right .., by
    simp only [relative, relativeP, LatticeAction.call_pack_right]⟩
  right x y y' := ⟨dist_pack_left .., LatticeAction.call_pack_left ..,
    by simp only [relative, relativeP, LatticeAction.call_pack_left],
    LatticeAction.pack_sup .., LatticeAction.pack_inf .., LatticeAction.pack_shift x y⟩
  continuous := continuous_pack
  simultaneous _ _ _ _ _ := (chord_pack' ..).symm
  opposite _ _ _ := by rw [LatticeAction.pack_shift, LatticeAction.shift_pack, shift_neg_cancel]

private lemma tensorBy (g : BoundedGenerator C.mood Y.bulk Y) : TensorBy C X Y g := by
  have cg (p q : Scroll C.mood X.bulk X) :=
    Scroll.CompatibleFactors.call_pack C (.briq p g) (.briq q g)
  refine ⟨cg, fun _ => (Scroll.pack_briq ..).symm, fun hg => ?_⟩
  let S := {x : StrictComponent C X | x.val.Strict}
  have d : Dense S := Zone.dense
  have point (x : S) :
      ∃ y : StrictComponent C (X ◇ Y), ∀ p : Scroll C.mood X.bulk X, x.val.val = p.lat C →
        y.val = (p.pack g.scroll).lat C := by
    obtain ⟨q,k⟩ := x.property
    have acc (p : Scroll C.mood X.bulk X) := Scroll.accurate_gen_right C p g
    have h := (acc q).same_pack (k.symm ▸ x.val.same) hg
    refine ⟨Zone.ofSettled _ (.of_valid (Scroll.strict ..) h), fun p e => ?_⟩
    rw [Zone.val_ofSettled, Scroll.pack, Scroll.pack, Scroll.lat_rescale, Scroll.lat_rescale,
      (acc q).congr (acc p) (k.trans e) rfl]
  choose f hf using point
  have raw (x y : S) : call (f x) (f y) = call x.val y.val := by
    obtain ⟨p,h⟩ := x.property
    obtain ⟨q,k⟩ := y.property
    funext s
    rw [← liftH_inj (H := OAI.Analysis.RealGerm C.ultra), Zone.liftH_call, Zone.liftH_call,
      hf x p h.symm, hf y q k.symm, cg, h, k]
  have iso : Isometry f := Isometry.of_dist_eq fun x y =>
    show dist (f x) (f y) = dist x.val y.val from
      GHZ.dist_eq_of_call (raw x y) (raw y x)
  have cont := (d.lipschitzWith_extend iso.lipschitzWith).continuous
  have read (x : StrictComponent C X) (p : Scroll C.mood X.bulk X) (h : x.val = p.lat C) :
      (d.extend f x).val = (p.pack g.scroll).lat C := by
    rw [show d.extend f x = f ⟨x,p,h.symm⟩ from d.extend_eq iso.continuous ⟨x,p,h.symm⟩]
    exact hf _ _ h
  have all (x y) : call (d.extend f x) (d.extend f y) = call x y := by
    funext s
    refine Zone.induction₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro x y hx hy
    let a : S := ⟨x,hx⟩
    let b : S := ⟨y,hy⟩
    change call (d.extend f a) (d.extend f b) s = _
    rw [d.extend_eq iso.continuous, d.extend_eq iso.continuous, raw]
  refine ⟨d.extend f, Isometry.of_dist_eq fun x y => GHZ.dist_eq_of_call (all x y) (all y x),
    fun x y => by simp only [relative, relativeP, all], read, fun x y h => ?_⟩
  refine Zone.induction x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  rintro x ⟨p,_,e⟩
  apply Zone.ext
  rw [read x.toStrictComponent p e.symm, Zone.val_toCourt]
  exact (Hall.val_pack_of_accurate x y (Scroll.accurate_gen_right C p g) e.symm h).symm

end Joint

public theorem JointClaim.of_prerequisites (k : OperatorBounds) : JointClaim :=
  ⟨k, fun _ C => ⟨Joint.system C, Joint.change C, Joint.product C, Joint.tensorBy C⟩⟩

end CentroidCosts
end OAI.NumberTheory.Transcendence.PeriodBounds
