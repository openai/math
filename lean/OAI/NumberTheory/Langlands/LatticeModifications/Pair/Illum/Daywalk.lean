module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Reading

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Dive
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.OneMark
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Curl
import OAI.NumberTheory.Langlands.LatticeModifications.SpinTape
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Duty
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Moor
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest

/-!
# Authentication paths through ordered-year unit waves

Every unit slate admits a path, `Daywalk`, to a pearl:
every step stays in Waves with canonical marker and mass one,
is a genuine tape, with year widths ordered and invertible reading.
Such paths are convenient for authenticating the kernel on a grid of
wires through arithmetic pearl tests. The pearl can be found with the
same yearly widths (a.e.) as well as same nominal width. All intermediate
step years lie between the nominal width (by `Approaches.le`) and
the starting years (a.e.). Thus for fixed years, e.g. when authenticating
peers of ordinary `Sunlet`s, fixed through all edges.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open Tide Hold Filter

set_option autoImplicit false

variable [Serre.Available.{0}] {p : (f.years I).Buttons} {s : ℕ → ℕ} {F : Face} {v : Qty}
  {B D : I → Qty}

abbrev Daywalk (F : Face) (v : Qty) (B : I → Qty) :=
  Tide.Route (fun a : Slate f U m => f.see U a.full)
    (fun a b d =>
      (∃ y z : I → Qty, Wave _ U m F a.box v y 1 ∧ Wave _ U m F b.box v z 1 ∧
        (∀ᶠ i in U.f, z i ≤ B i) ∧ ∀ᶠ i in U.f, y i ≤ z i) ∧
      ∃ g, a.voice b g = d)
    (fun a => a.Clicks F v)


section
variable [TowKit]
  {a b : Batch (f.press m).N} {y z : I → Qty}

private abbrev licht (hp : Primed U p s F m) (wa : Wave _ U m F a v y 1) : Slate f U m :=
  Slate.onSwarm hp (wa.swarm le_rfl)

private lemma trek (hp : Primed U p s F m)
    (t : Tow.Track (M := f.press m) U (fun _ => ⊤)
      (fun a y => Wave _ U m F a v y 1 ∧ ∀ᶠ i in U.f, y i ≤ B i) a y b z) :
    ∃ (wa : Wave _ U m F a v y 1) (wb : Wave _ U m F b v z 1), ∃ α,
      Daywalk F v B (licht hp wa) (licht hp wb) α := by
  induction t with
  | step g xa xb le _ gl =>
    obtain ⟨wa,_⟩ := xa
    obtain ⟨wb,bb⟩ := xb
    obtain ⟨i,_,hi⟩ := skiff_glide hp wa wb le g gl
    let A := licht hp wa
    let B := licht hp wb
    refine ⟨wa,wb,A.changeOf B i,.edge ⟨_,wa⟩ ⟨_,wb⟩ ⟨⟨_,_,wa,wb,bb,le⟩,g,?_⟩⟩
    have eq : A.solo.hom ≫ₐ i.hom = A.voice B g ≫ₐ B.solo.hom :=
      hi ▸ A.solo_meal B g
    simpa [Slate.changeOf] using congrArg (· ≫ₐ B.solo.inv) eq.symm
  | symm _ h =>
    obtain ⟨wa,wb,_,t⟩ := h
    exact ⟨wb,wa,_,t.symm⟩
  | trans _ _ h k =>
    obtain ⟨wa,_,_,t⟩ := h
    obtain ⟨_,wc,_,u⟩ := k
    exact ⟨wa,wc,_,t.trans u⟩

lemma daywalk (hp : Primed U p s F m) {a : Slate f U m} (w : Wave _ U m F a.box v y 1) :
    ∃ x : Pearl f U m F, x.fare = v ∧ x.year =ᶠ[U.f] y ∧ ∃ α, Daywalk F v y a x.slate α := by
  obtain ⟨t,rfl,mk,val,yr,_,_,path⟩ := quay hp w zero_lt_one
  obtain ⟨_,wb,α,d⟩ := trek hp (v := t.fare) (B := y) (path.mono fun _ _ k =>
    ⟨k.1, .of_forall <| k.2.1.elim (fun he => he ▸ fun _ => le_rfl)
      fun he => he ▸ snip_le _ y⟩)
  obtain ⟨_,v,_⟩ := val.swell hp
  rw [mk] at v
  refine ⟨⟨t,mk,val,⟨v.marked,v.white,wb.mass⟩⟩, rfl, yr, α,d⟩
end


variable {a b : Slate f U m}
  {α : IsoA (f.see U a.full) (f.see U b.full)}

lemma Daywalk.turn (e : Echo U f.W) (t : Daywalk F v B a b α) (k) :
    Daywalk F v B a b (e.d.moveIso k α) := by
  obtain ⟨k,rfl⟩ := U.cls_surjective k
  refine Tide.Route.rec (motive := fun a b α _ => Daywalk F v B a b (e.d.moveIso (U.cls k) α)) ?_ ?_ ?_ t
  · intro a b α x y z
    obtain ⟨h,g,r⟩ := z
    refine .edge x y ⟨h,g.spun k,?_⟩
    rw [Stored.moveIso_hom, ← r]
    refine Eq.trans ?_ (e.step.move_map k a.full b.full
      (fun i => (f.press m).fire i (g.val i))).symm
    apply (U.ranked _).map_congr_ae
    refine .of_forall fun i => ?_
    have z := (g.spun_fire k i).trans (f.W.pull_move f.tight.bind.t ((f.press m).fire i (g.val i)) (k i))
    exact z
  · exact fun _ h => h.symm
  · intro _ _ _ α β _ _ h g
    convert h.trans g using 1
    exact IsoA.ext (e.d.move_seq _ α.hom β.hom)

lemma Daywalk.compute {H : Ac} [Abel H] (t : Daywalk F v B a b α)
    {Y : Slate f U m → H} (K : (a : Slate f U m) → Sb (Y a))
    (M : ∀ {a b : Slate f U m}, a.Change b → IsoA (Y a) (Y b))
    (seq : ∀ {a b c : Slate f U m} (i : a.Change b) (j : b.Change c),
      (M (i.trans j)).hom = (M i).hom ≫ₐ (M j).hom)
    (edge : ∀ {a b : Slate f U m} {y z} {i : a.Change b},
      Wave _ U m F a.box v y 1 → Wave _ U m F b.box v z 1 →
      (∀ᶠ d in U.f, y d ≤ z d) →
      ∀ g, a.voice b g = i.hom → (M i).hom.push (K a) = K b) :
    (M α).hom.push (K a) = K b := by
  refine Tide.Route.rec (motive := fun a b i _ => (M i).hom.push (K a) = K b) ?_ ?_ ?_ t
  · rintro _ _ _ _ _ ⟨⟨_,_,ha,hb,_,l⟩,g,eq⟩
    exact edge ha hb l g eq
  · intro _ _ i _ h
    have : (M i).hom ≫ₐ (M i.symm).hom = aid _ := by
      apply (M i).hom_monic.cancel.mp
      rw [← seq, ← seq, IsoA.self_trans_symm, IsoA.refl_trans, Mor.aid_seq]
    rw [← h, ← Mor.seq_push, this, Mor.aid_push]
  · intro _ _ _ _ _ _ _ h k
    rw [seq, Mor.seq_push, h, k]


open Stereo

variable {Z : Type} [GeneralizedBooleanAlgebra Z]
  {r : Recipe U (f.lamp m) Z} {wide fee}
  {t : Twin} (h : r.Good (m.station U t.face) wide fee)

variable (wet : Soak t.face r wide)
include h wet

private lemma across {c d : Slate f U m}
    (i : IsoA (f.see U (a.full ⊗ₒ b.full)) (f.see U (c.full ⊗ₒ d.full)))
    (x : a.Splits b) (y : c.Splits d)
    (ok : wide v) {u w}
    (ha : Wave _ U m t.face (a.box.mul b.box) v u 1)
    (hb : Wave _ U m t.face (c.box.mul d.box) v w 1)
    (le : ∀ᶠ j in U.f, u j ≤ w j)
    (g : Tape (f.press m) _ _)
    (eq : i.hom ≫ₐ c.fuse d = a.fuse b ≫ₐ mealMap U (f.lamp m) g)
    (z : Z) :
    i.hom.push ((f.see U).sub (a.frame b r v z)) = (f.see U).sub (c.frame d r v z) := by
  rw [wet.crop x.poses ok ha, wet.crop y.poses ok hb]
  have k : (mealMap U (f.lamp m) g).IsIso :=
    (eq ▸ i.hom_isIso.seq y.fuse).of_seq_right x.fuse
  refine iso_switch i.hom_isIso k eq ?_
  exact congrFun (revenue_eq ((revenue_push k.iso).mp (h.earns ok ha))
    (h.earns ok hb) (h.sends ok ha ok hb le_rfl le g)) z

variable {w : Qty} {c d : Slate f U m} {β : c.Change d}

variable (e : Echo U f.W) (re : Ready U p s t m)

omit [Serre.Available] wet h in
private lemma fracture (re : Ready U p s t m) {u j}
    (ha : Wave _ U m t.fx a.box v u 1) (hb : Wave _ U m t.fy b.box w j 1) : a.Splits b :=
  Slate.splits re (Slate.Clicks.floats ⟨_,ha⟩) (Slate.Clicks.floats ⟨_,hb⟩)

include re
lemma Daywalk.left (ok : wide (v+w)) (x : Daywalk t.fx v B a b α) (y : c.Clicks t.fy w)
    (z : Z) :
    ReadsLeft e.A α (a.frame c r (v+w) z) (b.frame c r (v+w) z) := by
  refine x.compute (fun a => (f.see U).sub (a.frame c r (v+w) z)) (fun i => e.A.wrIso i c.full)
    (fun _ _ => e.A.wr_seq _ _ _) ?_
  intro _ _ _ _ i ha hb le g eq
  obtain ⟨_,hc⟩ := y
  refine across h wet _ (fracture re ha hc) (fracture re hb hc) ok
    (joint_click re ha hc) (joint_click re hb hc) ?_ (g.wr c.box) ?_ _
  · exact le.mono fun _ k => add_le_add_left k _
  · change (e.A.wr i.hom _) ≫ₐ _ = _
    exact (eq ▸ Slate.fuse_wr e g (fracture re ha hc).poses (fracture re hb hc).poses)

lemma Daywalk.right (ok : wide (v+w)) (x : b.Clicks t.fx v) (y : Daywalk t.fy w D c d β)
    (z : Z) :
    ReadsRight e.A β (b.frame c r (v+w) z) (b.frame d r (v+w) z) := by
  refine y.compute (fun c => (f.see U).sub (b.frame c r (v+w) z)) (fun i => e.A.wlIso b.full i)
    (fun _ _ => e.A.wl_seq _ _ _) ?_
  intro _ _ _ _ i hc hd le g eq
  obtain ⟨_,hb⟩ := x
  refine across h wet _ (fracture re hb hc) (fracture re hb hd) ok
    (joint_click re hb hc) (joint_click re hb hd) ?_ (g.wl b.box) ?_ _
  · exact le.mono fun _ k => add_le_add_right k _
  · change (e.A.wl _ i.hom) ≫ₐ _ = _
    exact (eq ▸ Slate.fuse_wl e g (fracture re hb hc).poses (fracture re hb hd).poses)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
