module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TieLoom
public import OAI.NumberTheory.Langlands.AG.TinyAPI
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

/-! # Pure lifts for looms -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm
open _root_.CategoryTheory AG Space Tiny Filter

namespace Beat

open Langlands

variable {k : Type} [Field k] {W X Y Z : Space k}

theorem fiber [ChartedAPI k]
    {I : QIdeal X} {z : Z ⟶ X} (cz : Center I.vanishing z)
    (cy : Charted Y) (f : Y ⟶ X) :
    Center (I.pull f).vanishing (pb.fst f z) where
  total := cy
  special := cy.pb cz.special cz.total ..
  closedImm := ChartedAPI.closed_base cz.closedImm (pb.isPullback _ _).flip
  range := by rw [(pb.isPullback ..).range_ptMap, cz.range, QIdeal.vanishing_pull]

lemma van_mono {I J : QIdeal X} (h : I ≤ J) : J.vanishing ⊆ I.vanishing := by
  intro t
  cases t with
  | point A x p => exact fun hp => (h x).trans hp

lemma van_one (s : (QC.unit X).Sec) :
    (QIdeal.spanOne s).vanishing = s.zeroSet := by
  ext p
  induction p using Pt.inductionField with
  | point A x =>
    rw [s.zeroSet_field]
    change ((QIdeal.spanOne s).val x ≤ ⊥) ↔ _
    rw [QIdeal.val_spanOne, Ideal.span_singleton_le_iff_mem]
    exact Iff.rfl

variable {G : GD X} (M : EQC G) (a : Y ⟶ G.arr) (f g : Y ⟶ X)
  (e : ∀ {A} (x : Y A), G.Edge (a.app x) (f.app x) (g.app x))

def move : (QC.pull f).obj M.val ⟶ (QC.pull g).obj M.val where
  app x := M.act (e x)
  app_add _ := map_add _
  app_smul _ := map_smul _
  naturality := by
    intro A B x y φ h v
    exact (M.map_act φ (e x) (e y)
      (by rw [← f.naturality,h]) (by rw [← g.naturality,h])
      (by rw [← a.naturality,h]) v).symm

instance : IsIso (move M a f g e) :=
  QC.isIso_of_app_bijective _ fun _ x => M.act_bij (e x)

def moveIso := asIso (move M a f g e)

end Beat

variable {R : Roster} {S : Shape R} {O : Layer S} {X : Farm O}

namespace Beat

abbrev regular (X : Farm O) : X.AccentLink := ⟨_, X.gd.src, X.gd.tgt⟩

lemma nice (c : X.ClearBase) : (regular X).Nice where
  chart := c.chartArr
  time := by ext; exact (X.invariant _).symm
  projects hw u x h := by
    obtain ⟨a,p,q,_⟩ := c.mirrors hw u x h
    exact ⟨a,p,q⟩

lemma trim [ChartedAPI R.k] [TinyAPI R.k] (c : X.ClearBase)
    {a : X.Accent} (ha : a.Nice) {s}
    (hs : IsClosed s) (st : X.special.gd.Stable s) :
    ∃ J, a.Pure J ∧ J.vanishing = ptMap X.spIncl '' s := by
  obtain ⟨K, keep, fg, van⟩ := c.trim hs st
  let I := QIdeal.spanOne X.param.sec
  have vi : I.vanishing = X.param.sec.zeroSet := van_one _
  have cz : Center I.vanishing X.spIncl :=
    ⟨c.chart, c.special, c.closed, c.range.trans vi.symm⟩
  obtain ⟨J, h⟩ := TinyAPI.lift (QIdeal.fg_spanOne _) cz fg
  have push (b : X.AccentLink) (nb : b.Nice) :
      ∀ᶠ n in atTop, (J n).pull b.f = (J n).pull b.g := by
    have v := fiber cz nb.chart b.f
    obtain ⟨u,us,ut⟩ := nb.projects v.special _ _ (pb.isPullback _ _).w.symm
    apply h.eq ?_ v (pb.isPullback ..).w.symm ((Category.assoc ..).trans ut)
    · rw [← us]; exact keep.pull u
    · rw [QIdeal.pull_spanOne,QIdeal.pull_spanOne]
      congr 1
      ext A x
      exact congrArg (core.proj R.p A) (congrArg (fun f => Space.Hom.app f x) nb.time)
  obtain ⟨n,each,all⟩ := ((push _ (nice c)).and
    ((eventually_all_finite ha.1).mpr fun b hb => push b (ha.2 b hb))).exists
  have sub : (J n).vanishing ⊆ I.vanishing := van_mono (h.le _)
  refine ⟨J n, ⟨h.fg _, vi ▸ sub, each, all⟩, ?_⟩
  rw [← van, ← h.pull n, QIdeal.vanishing_pull, Set.image_preimage_eq_inter_range, cz.range,
    Set.inter_eq_left.mpr sub]
variable {s : Set X.special.space.Pt}

abbrev inc (X : Farm O) (s : Set X.special.space.Pt) :=
  (X.special.space.red s).ι
abbrev groove (X : Farm O) (s : Set X.special.space.Pt) :=
  X.special.gd.restrict (inc X s)
abbrev neck (X : Farm O) (s : Set X.special.space.Pt) := inc X s ≫ X.spIncl

structure Stroke (I : QIdeal X.space) (s : Set X.special.space.Pt) (b : X.AccentLink) where
  hv : Center (I.pull b.f).vanishing (pb.fst b.f (neck X s))
  fg : I.pull b.f = I.pull b.g
  u : pb b.f (neck X s) ⟶ (groove X s).arr
  g : pb b.f (neck X s) ⟶ (X.special.space.red s).space
  edge {A} (x : (pb b.f (neck X s)) A) :
    (groove X s).Edge (u.app x) ((pb.snd ..).app x) (g.app x)
  gate : g ≫ neck X s = pb.fst _ _ ≫ b.g

variable {I : QIdeal X.space}

def Stroke.voicing {b : X.AccentLink} (l : Stroke I s b)
    (n : Notch (groove X s)) (v : n.Valid) :
    Edge I (neck X s) (fun _ : Unit => n.line.val) (fun _ => n.sec) where
  U := _
  f := b.f
  g := b.g
  fg := l.fg
  V := _
  v := _
  hv := l.hv
  F := _
  G := _
  sf := (pb.isPullback ..).w.symm
  sg := l.gate
  e _ := moveIso n.line.sheaf l.u _ _ l.edge
  eq _ := by ext; exact v.invariant (l.edge _)
def Stroke.Returns (l : Stroke I s (regular X)) : Prop :=
  ∀ {W : Space R.k} (d : W ⟶ _) (a : W ⟶ X.special.gd.arr),
    a ≫ X.gdSp.arr = d ≫ pb.fst X.gd.src (neck X s) →
    d ≫ l.u ≫ (X.special.gd.restrictMap _).arr = a

section

variable [ChartedAPI R.k] (st : X.special.gd.Stable s)

include st in
lemma implement {b : X.AccentLink}
    (hv : Center (I.pull b.f).vanishing (pb.fst b.f (neck X s)))
    (fg : I.pull b.f = I.pull b.g)
    (a : pb b.f (neck X s) ⟶ X.special.gd.arr)
    (e : a ≫ X.special.gd.src = pb.snd .. ≫ inc X s)
    (d : a ≫ X.special.gd.tgt ≫ X.spIncl = pb.fst _ _ ≫ b.g) :
    ∃ l : Stroke I s b, l.u ≫ (X.special.gd.restrictMap _).arr = a := by
  obtain ⟨g,hg⟩ := hv.special.reduced.exists_red_lift (T := s) (a ≫ X.special.gd.tgt) (by
    rintro _ ⟨x,rfl⟩
    rw [ptMap_comp]
    apply (st _).mp
    rw [← ptMap_comp,e,ptMap_comp]
    exact (range_red s).le (Set.mem_range_self _))
  let u : pb b.f (neck X s) ⟶ (groove X s).arr := {
    app x := ⟨(pb.snd ..).app x, g.app x, a.app x, congrArg (fun v => Space.Hom.app v x) e,
      congrArg (fun v => Space.Hom.app v x) hg.symm⟩
    naturality := by
      intro A B φ x
      exact GD.Restrict.Arrow.ext
        ((pb.snd b.f (neck X s)).naturality φ x) (g.naturality φ x) (a.naturality φ x)
  }
  exact ⟨⟨hv,fg,u,g,fun _ => ⟨rfl,rfl⟩, by
    unfold neck
    rw [← Category.assoc,hg,Category.assoc]; exact d⟩,rfl⟩
include st in
lemma dominant (c : X.ClearBase) (cz : Center I.vanishing (neck X s))
    (keep : X.gd.KeepsIdeal I) :
    ∃ l : Stroke I s (regular X), l.Returns := by
  have v := fiber cz c.chartArr X.gd.src
  obtain ⟨a,e,d,r⟩ := c.mirrors v.special (pb.fst ..) (pb.snd .. ≫ inc X s)
    ((Category.assoc ..).trans (pb.isPullback ..).w.symm)
  obtain ⟨l,hl⟩ := implement st (b := regular X) v keep a e d
  exact ⟨l, fun t b h => by rw [hl]; exact r t b h⟩

include st in
lemma harmony (cz : Center I.vanishing (neck X s))
    {b : X.AccentLink} (nb : b.Nice) (fg : I.pull b.f = I.pull b.g) :
    Nonempty (Stroke I s b) := by
  have v := fiber cz nb.chart b.f
  obtain ⟨a,e,d⟩ := nb.projects v.special (pb.fst ..) (pb.snd .. ≫ inc X s)
    ((Category.assoc ..).trans (pb.isPullback ..).w.symm)
  obtain ⟨l,_⟩ := implement st v fg a e d
  exact ⟨l⟩

end

/-- Clip with a distinguished comparison edge, generated by the farm's
total arrows. -/
structure Hit (a : X.Accent) (s : Set X.special.space.Pt)
    (n : Notch (groove X s)) where
  I : QIdeal X.space
  center : Center I.vanishing (neck X s)
  sub : I.vanishing ⊆ X.param.sec.zeroSet
  l : Stroke I s (regular X)
  returns : l.Returns
  valid : n.Valid
  Φ : Set (Edge I (neck X s) (fun _ : Unit => n.line.val) (fun _ => n.sec))
  edge : l.voicing n valid ∈ Φ
  j : QIdeal X.space
  J : QIdeal X.space
  small : a.Pure j
  large : a.Pure J
  clip : GeneralClip Φ j J

variable {a : X.Accent} {n : Notch (groove X s)}

lemma clip [ChartedAPI R.k] [TinyAPI R.k] (c : X.ClearBase) (ha : a.Nice)
    (cs : IsClosed s) (st : X.special.gd.Stable s)
    (v : n.Valid) : Nonempty (Hit a s n) := by
  obtain ⟨I,p,e⟩ := trim c ha cs st
  have cz : Center I.vanishing (neck X s) := {
    total := c.chart
    special := c.special.red cs.isLocallyClosed
    closedImm := (c.special.red_closed cs).comp c.closed
    range := by rw [neck,inc,ptMap_comp', Set.range_comp, range_red, e] }
  obtain ⟨l,r⟩ := dominant st c cz p.keeps
  let echo (b : a) := (harmony st cz (ha.2 b.val b.property)
    (p.respects _ b.property)).some.voicing n v
  let lead := l.voicing n v
  let Φ := insert lead (Set.range echo)
  have e₀ : lead ∈ Φ := Set.mem_insert ..
  have e' b : echo b ∈ Φ := Set.mem_insert_of_mem _ (Set.mem_range_self b)
  have : Finite a := ha.1
  obtain ⟨j,J,h⟩ := TinyAPI.general p.fg cz (Φ := Φ) ((Set.finite_range echo).insert _)
  have sub : j.vanishing ⊆ X.param.sec.zeroSet := h.small_vanishing.le.trans p.sub
  exact ⟨⟨I,cz,p.sub,l,r,v,Φ,e₀,j,J,
    ⟨h.small_fg,sub,h.small_eq e₀,fun b hb => h.small_eq (e' ⟨b,hb⟩)⟩,
    ⟨h.fg,(van_mono h.le).trans sub,h.eq e₀,fun b hb => h.eq (e' ⟨b,hb⟩)⟩,
    h⟩⟩

namespace Hit
variable (h : Hit a s n)

lemma small_vanishing : h.j.vanishing = ptMap X.spIncl '' s := by
  rw [h.clip.small_vanishing,← h.center.range,neck,inc,ptMap_comp',Set.range_comp,range_red]

lemma vanishing : h.J.vanishing =
    ptMap X.spIncl '' (ptMap (inc X s) '' n.sec.zeroSet) := by
  rw [h.clip.vanishing,neck,ptMap_comp', ← Set.image_image]
  simp [Set.image_image]

lemma pull : h.J.pull (neck X s) = (QIdeal.Stamp.ofSec n.line.val n.sec).ideal := by
  rw [h.clip.pull,iSup_const]

def reed : X.Reed := ⟨h.J,n.rate⟩
def zone : Set X.param.Touch := {z | X.testVal h.J z < X.testVal h.j z}

end Hit
end Beat
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm
