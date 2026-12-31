module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bulk.Thread
public import OAI.NumberTheory.Langlands.ULPlan.Fun
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Porch
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Viewport
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterGrain

/-!
# Annual displays in absolute air (actual side)

* `Office.Stout.sight` at a paid stamp: a subquotient with rims the
  chosen claims. Applies when Stout is known (see `Office.Rules.stout`).
* `Viewer.ClearGlass.sight` at a bare stamp: an isomorphism.

Both represent the reader in absolute air by a square on every
leased (resp. every) arrow. Length and exactness via
`LightPath.elen_inlay` and `LightPath.inlay_exact`.
-/

@[expose] public section

/-!
## Inlay of clear (amber) glass in absolute air

Complements `LightPath.beam`, which targets haze. We go directly
to ridge by exact functors preserving absolute lengths, to allow
posting together with a kiosk.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.LightPath

open scoped Ac

variable {I : Type} {p : I → Film} {H : I → Heart}
  (L : LightPath p H)
  (U : UFrame I)

lemma ridge_weight (i) (x : (H i).C) :
    (ridge U p).plan.weight i (L.inc i x) = (tray U H).weight i x := by
  change ENNReal.ofReal (p i).factor *
      ENNReal.ofReal (len (p i).C (L.inc i x)) =
    ENNReal.ofReal (len (H i).C x)
  rw [← ENNReal.ofReal_mul (p i).pos.le,
    ← (p i).cost_clear (L.clear i x), L.cost]

lemma ridge_pass :
    (tray U H).Pass (ridge U p).plan
      (fun i => ((tray U H).eval i).seq (L.inc i)) where
  ok _ := trivial
  exact := Filter.Eventually.of_forall fun i =>
    ((tray U H).eval_exact i).seq (L.sat i).exact
  mass x := by
    change _ = (tray U H).mass _
    unfold ULPlan.mass
    simp only [AF.seq_obj, L.ridge_weight]

variable [Serre.Available.{0}]

def inlay : AF (glass U H).C (ridge U p).plan.cat :=
  ULPlan.send _ _ _ (L.ridge_pass U)

lemma inlay_exact : (L.inlay U).Exact :=
  ULPlan.send_exact _ _ _ (L.ridge_pass U)

lemma elen_inlay (x : (glass U H).C) :
    elen _ (L.inlay U x) = ENNReal.ofReal (len _ x) :=
  (ULPlan.elen_send ..).trans ((tray U H).ofReal_len x).symm

lemma inlay_map (X Y : (tray U H).cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (L.inlay U).map ((tray U H).map X Y f) =
      (ridge U p).thread (fun i => (L.inc i).map (f i)) :=
  ULPlan.send_map ..

variable (X Y : ∀ i, (H i).C)

def elbow (x : (tray U H).ok X) :
    IsoA ((ridge U p).obj fun i => L.inc i (X i))
      (L.inlay U ((tray U H).totalObj X)) :=
  (L.inlay U).iso ((tray U H).totalIso X x).symm

lemma elbow_inv (x : (tray U H).ok X) (y : (tray U H).ok Y)
    (f : ∀ i, Mor (X i) (Y i)) :
    (L.inlay U).map ((tray U H).totalMap X Y f) ≫ₐ (L.elbow U Y y).inv =
      (L.elbow U X x).inv ≫ₐ (ridge U p).thread (fun i => (L.inc i).map (f i)) := by
  have h := congrArg (L.inlay U).map ((tray U H).totalMap_hom X Y x y f)
  rw [AF.map_seq, AF.map_seq, inlay_map] at h
  exact h

lemma elbow_hom (x : (tray U H).ok X) (y : (tray U H).ok Y)
    (f : ∀ i, Mor (X i) (Y i)) :
    (L.elbow U X x).hom ≫ₐ (L.inlay U).map ((tray U H).totalMap X Y f) =
      (ridge U p).thread (fun i => (L.inc i).map (f i)) ≫ₐ (L.elbow U Y y).hom := by
  rw [IsoA.hom_seq_eq_iff, ← Mor.seq_assoc]
  symm
  rw [IsoA.seq_hom_eq_iff]
  exact (L.elbow_inv U X Y x y f).symm

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.LightPath
end

/-!
## Absolute display of ports

When annual cuts present a port by absolute agreement (as for
`Office.Stout`), we display the pixel/flash in the absolute
air with rims literally the cuts.

This complements the `Ports.Good.sq` display in haze. To avoid
needing lifting arguments between the two categories, we start
afresh with the annual projector. The existing span result about
flash (in amber itself) and absolute rim clearance identify the
induced map.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter
open scoped Ac

namespace Port

variable {p : Film} (a : Port p)

theorem proj_epic_abs : a.proj.Epic := by
  rw [a.proj_eq]
  exact a.quotient_epic.seq (Sb.proj_epic _)

theorem proj_kernel_abs :
    a.hi.incl.push a.proj.ker = (p.depth a.X).push a.hi ⊔ (a.lo ⊓ a.hi) := by
  have eq : (p.depth a.gapObj).range =
      a.quotient.push (p.depth a.hi.obj).range := by
    rw [← Mor.range_seq, ← p.natural, Mor.range_seq, a.quotient_epic.range,
      Mor.push_top]
  have ks : a.skim.ker = (p.depth a.gapObj).range := Sb.ker_proj _
  rw [a.proj_eq, Mor.ker_seq, ks, eq, Mor.pull_push, a.quotient_ker,
    Mor.push_sup, Mor.push_pull, Sb.range_incl, ← Mor.range_seq, ← p.natural, Mor.range_seq,
    Sb.range_incl]

end Port

variable {I : Type} {U : UFrame I} {p : I → Film} [Serre.Available.{0}]

/-- Absolute counterpart of `light`. -/
abbrev backing (U : UFrame I) (p : I → Film) :=
  (amberPath p).inlay U

namespace Ports.Good

variable {a : Ports p} (ha : Good U a)

def eyelet : Sq ((ridge U p).obj fun i => (a i).X) (backing U p (pixel U a)) :=
  Sq.span ((ridge U p).thread (fun i => (a i).hi.incl))
    ((ridge U p).thread (fun i => (a i).proj) ≫ₐ
      ((amberPath p).elbow U (fun i => (a i).value) ha.ok).hom)
    (by apply ULPlan.map_monic; exact Eventually.of_forall fun i => (a i).hi.incl_monic)
    (by
      refine Mor.Epic.seq ?_ (IsoA.hom_epic _)
      apply ULPlan.map_epic
      exact Eventually.of_forall fun i => (a i).proj_epic_abs)

theorem eyelet_hi :
    ha.eyelet.hi = (ridge U p).shard fun i => (a i).hi := by
  rw [eyelet, Sq.span_hi, Bulk.thread, ← ULPlan.sub_range]
  simp only [Sb.range_incl]

theorem eyelet_lo :
    ha.eyelet.lo =
      ((ridge U p).thread fun i => (p i).depth (a i).X).push
        ((ridge U p).shard fun i => (a i).hi) ⊔
      ((ridge U p).shard (fun i => (a i).lo) ⊓ (ridge U p).shard fun i => (a i).hi) := by
  erw [eyelet, Sq.span_lo, Mor.ker_seq, (IsoA.hom_monic _).ker, Mor.pull_bot]
  unfold Bulk.thread Bulk.shard
  rw [← ULPlan.sub_ker, ← ULPlan.sub_push, ← ULPlan.sub_push, ← ULPlan.sub_inf,
    ← ULPlan.sub_sup]
  exact congrArg _ (funext fun i => (a i).proj_kernel_abs)

omit [Serre.Available] in
private theorem square_trial {C : Ac} [Abel C] {X Y A B Z W T S : C}
    {i : Mor Z X} {p : Mor Z A} {j : Mor W Y} {d : Mor W B}
    {hi : i.Monic} {hp : p.Epic} {hj : j.Monic} {hd : d.Epic}
    {f : Mor X Y} {g : Mor A B}
    (h : (Sq.span i p hi hp).Carries (Sq.span j d hj hd) f)
    (l : Mor T Z) (r : Mor T W) (u : Mor T S) (low : Mor S A) (high : Mor S B)
    (lr : l ≫ₐ i ≫ₐ f = r ≫ₐ j)
    (ul : u ≫ₐ low = l ≫ₐ p) (ur : u ≫ₐ high = r ≫ₐ d)
    (eu : u.Epic) (el : low.Epic) (comm : low ≫ₐ g = high) :
    (Sq.span i p hi hp).Square (Sq.span j d hj hd) f g := by
  have e : g = h.map := by
    apply el.cancel.mp
    rw [comm]
    apply eu.cancel.mp
    rw [ur, ← Mor.seq_assoc, ul]
    symm
    refine Mor.ext fun x => ?_
    simp only [Mor.seq_apply]
    have k : (Sq.span i p hi hp).has (i (l x)) (p (l x)) :=
      Sq.span_has.mpr ⟨_,rfl,rfl⟩
    have t := h.square k
    have z := congrArg (fun a : Mor T Y => a x) lr
    simp only [Mor.seq_apply] at z
    rw [z] at t
    exact Sq.uniq _ t (Sq.span_has.mpr ⟨_,rfl,rfl⟩)
  exact e.symm ▸ h.square

private theorem elbow_push {X Y : ∀ i, (p i).Short.C}
    (x : (resin U p).ok X) (y : (resin U p).ok Y)
    (f : ∀ i, Mor (X i) (Y i)) {Z W : ∀ i, (p i).C}
    (u : ∀ i, Mor (Z i) ((p i).incl (X i))) (v : ∀ i, Mor (W i) ((p i).incl (Y i)))
    (l : ∀ i, Mor (Z i) (W i))
    (h : ∀ i, u i ≫ₐ (p i).incl.map (f i) = l i ≫ₐ v i) :
    ((ridge U p).thread u ≫ₐ ((amberPath p).elbow U X x).hom) ≫ₐ
      (backing U p).map ((resin U p).totalMap X Y f) =
    (ridge U p).thread l ≫ₐ
      (ridge U p).thread v ≫ₐ ((amberPath p).elbow U Y y).hom := by
  erw [Mor.seq_assoc, (amberPath p).elbow_hom U X Y x y f, ← Mor.seq_assoc, Bulk.thread_seq]
  have e : (ridge U p).thread (fun i => u i ≫ₐ ((amberPath p).inc i).map (f i)) =
      (ridge U p).thread l ≫ₐ (ridge U p).thread v := by
    rw [Bulk.thread_seq]
    exact congrArg _ (funext h)
  rw [e, Mor.seq_assoc]

variable {b : Ports p} (hb : Good U b) (f : ∀ i, Mor (a i).X (b i).X)

theorem eyelet_square
    (hh : ((haze U p).fuse.map f).push (a.hi U) ≤ b.hi U)
    (hl : ((haze U p).fuse.map f).push (a.lo U) ≤ b.lo U)
    (h : ha.eyelet.Carries hb.eyelet ((ridge U p).thread f)) :
    ha.eyelet.Square hb.eyelet ((ridge U p).thread f)
      ((backing U p).map (flash U a b f)) := by
  obtain ⟨el,comm,_⟩ := ha.span hb f hh hl
  refine square_trial h
    ((ridge U p).thread fun i => (a i).l (b i) (f i))
    ((ridge U p).thread fun i => (a i).r (b i) (f i))
    (((ridge U p).thread fun i => (a i).ascend (b i) (f i)) ≫ₐ
      ((amberPath p).elbow U _ (ha.peak_ok hb f)).hom)
    ((backing U p).map (low U a b f)) ((backing U p).map (high U a b f))
    ?_ ?_ ?_ ?_ ((amberPath p).inlay_exact U |>.map_epic el) ?_
  · rw [Bulk.thread_seq, Bulk.thread_seq, Bulk.thread_seq]
    exact congrArg _ (funext fun i => (a i).lr (b i) (f i))
  · exact elbow_push _ _ _ _ _ _ (fun i => (a i).ascend_low (b i) (f i))
  · exact elbow_push _ _ _ _ _ _ (fun i => (a i).ascend_high (b i) (f i))
  · refine Mor.Epic.seq ?_ (IsoA.hom_epic _)
    apply ULPlan.map_epic
    exact Eventually.of_forall fun i => (a i).ascend_epic (b i) (f i)
  · rw [← AF.map_seq, comm]

end Ports.Good
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
end

/-! ## Display both readers -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter
open scoped Ac

variable {I D : Type} {M : Machine I} [Serre.Available.{0}]

namespace Office

abbrev backing (o : Office M D) (s : Station I) :
    AF (o.reader s.U).heart.C (ridge s.U o.ink).plan.cat :=
  PIT.backing s.U o.ink

namespace Stout

variable {o : Office M D} {s : Station I} {x y : Sheet M.N D}
  (hx : o.Stout s x) (hy : o.Stout s y)

def sight : Sq (o.land s x) (o.backing s ((o.reader s.U).obj x)) :=
  hx.toTight.toRules.good.eyelet

include hx in
theorem room (b) :
    (ridge s.U o.ink).shard (o.room x b) = o.ridgeCut s x b :=
  (hx.claim b hx.auth).symm

theorem sight_hi : hx.sight.hi = o.ridgeCut s x false :=
  hx.toTight.toRules.good.eyelet_hi.trans (hx.room false)

theorem sight_lo : hx.sight.lo = o.ridgeCut s x true := by
  let m := ridge s.U o.ink
  let f := fun i => (o.ink i).depth (o.obj x.box i)
  refine hx.toTight.toRules.good.eyelet_lo.trans ?_
  change (m.thread f).push (m.shard (o.room x false)) ⊔
    (m.shard (o.room x true) ⊓ m.shard (o.room x false)) = _
  have inc : o.ridgeCut s x true ≤ o.ridgeCut s x false := by
    rw [← o.ridge_lo, ← o.ridge_hi]; exact Sq.lo_le_hi _
  have deep : (m.thread f).push (o.ridgeCut s x false) ≤ o.ridgeCut s x true := by
    rw [Bulk.thread, ridgeCut, ridge.sub, ← ULPlan.sub_push]
    exact m.plan.sub_mono _ fun i => (o.pin s x i).deep
  rw [hx.room, hx.room, inf_of_le_left inc, sup_of_le_right deep]

theorem sight_rim (b) {r : Receipts M x.box} (hr : Receipts.Valid s.U r) :
    hx.sight.rim b = (ridge s.U o.ink).shard ((o.rate x b).claim r) := by
  refine Eq.trans ?_ (hx.claim b hr)
  cases b
  · exact hx.sight_hi
  · exact hx.sight_lo

theorem sight_square (f : MX M x.box y.box) (h : (o.lease s).pass false x y f) :
    hx.sight.Square hy.sight
      ((ridge s.U o.ink).thread (o.map f))
      ((o.backing s).map ((o.reader s.U).map x y f)) := by
  have fog := (hx.toTight.toRules.pass_false_iff hy.toTight.toRules f).mp h
  refine hx.toTight.toRules.good.eyelet_square hy.toTight.toRules.good (o.map f)
    (fog false) (fog true) ?_
  change hx.sight.Carries hy.sight _
  constructor
  · rw [hx.sight_lo, hy.sight_lo]
    exact hx.toTight.cliff hy.toTight f false h true
  · rw [hx.sight_hi, hy.sight_hi]
    exact hx.toTight.cliff hy.toTight f false h false

end Stout
end Office

namespace Viewer.ClearGlass

variable {v : Viewer M} (g : v.ClearGlass) (s : Station I)

abbrev backing := g.path.inlay s.U

def sightIso (x : Sheet M.N D) (hx : v.Bounded s x.box) :
    IsoA ((ridge s.U (fun i => (v.lamp i).film)).obj (v.obj x.box))
      (g.backing s ((v.reader s.U).obj x)) :=
  g.path.elbow s.U _ (g.ok s hx)

def sight (x : Sheet M.N D) (hx : v.Bounded s x.box) :=
  Sq.epi _ (g.sightIso s x hx).hom_epic

variable {x y : Sheet M.N D} (hx : v.Bounded s x.box) (hy : v.Bounded s y.box)

theorem sight_hi : (g.sight s x hx).hi = ⊤ :=
  Sq.epi_hi ..

theorem sight_lo : (g.sight s x hx).lo = ⊥ :=
  (Sq.epi_lo ..).trans (g.sightIso s x hx).hom_monic.ker

theorem sight_square (f : MX M x.box y.box) :
    (g.sight s x hx).Square (g.sight s y hy)
      ((ridge s.U (fun i => (v.lamp i).film)).thread (v.map f))
      ((g.backing s).map ((v.reader s.U).map x y f)) := by
  intro a b h
  rw [sight, Sq.epi_has] at h ⊢
  rw [← h, ← Mor.seq_apply, ← Mor.seq_apply]
  have comm := g.path.elbow_hom s.U _ _ (g.ok s hx) (g.ok s hy) (v.map f)
  exact congrArg (fun p : Mor _ _ => p.act a) comm.symm
