module

public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
public import OAI.NumberTheory.Langlands.LatticeModifications.Shunt
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Ascent
public import OAI.NumberTheory.Langlands.LatticeModifications.SunDial
public import OAI.NumberTheory.Langlands.LatticeModifications.Stairs
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tint
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Twin
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Bow
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridLaw

/-! # Through every common packet, synchronized atlas pencils -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications
open PIT Probe Supply _root_.CategoryTheory Filter Lab

namespace PIT.Forge

-- Same private helpers as in PIT/Bearing for the twin dial lemma.
namespace VaneAux

open scoped Ac

variable {I σ β : Type} [Finite σ]

section

variable {B : Bench} {r r' : Graded B.N Grade} {S : Tokens}
variable [Finite β] {n : ℕ}

private theorem grab [TintLaw] {J : Type} [Finite J]
    (P : Panel r J β) (d : β) (u : r.Covers r' S)
    (inside : ∀ j, P.word j ⊆ S) (w : Finset J) :
    (P.grab d w).clone r' = (P.dye (pasteDye r r')).grab d w := by
  have obj := u.obj (Housed.deg
    (show P.bag w ⊆ S from Finset.biUnion_subset.mpr fun j _ => inside j))
  refine Car.Twin.clone_eq ⟨obj, ?_⟩
  erw [← TintLaw.grab P _ _ d w (TintLaw.paste u) inside]
  simpa using ArrowEq.seq (ArrowEq.rfl (f := (P.grab d w).arr))
    ((ArrowEq.tensor (ArrowEq.rfl (f := aid _)) (paste_arrow _ obj)).map B.F)

private theorem frame [TintLaw] (c : Capsule r n β) (d : β) (u : r.Covers r' S)
    (inside : (c.frame d).Inside S) :
    (c.frame d).clone r' = (c.dye (pasteDye r r')).frame d := by
  exact congrArg (fun g => Grid.Frame.mk c.k (.mk _ c.word g) c.anchor c.aux)
    (funext (grab c.panel d u inside.rack))

variable {m : σ → ℕ}

private theorem arrow (F : Atlas.Frame r m) (G : Atlas.Frame r' m)
    (u : r.Covers r' S) (i : F.Inside S)
    (e : F.clone r' = G) (p : G.pkt = F.pkt)
    {x y} (f : bundle m x ⟶ bundle m y) :
    (F.arrow f).Twin (p ▸ G.arrow f) := by
  subst G
  exact i.arrow u f

end


end VaneAux

variable {I : Type} {M : Machine I} {σ : Type} [Finite σ] {p : σ → Forge M}

@[implicit_reducible]
def Wheel.lodge (x : Wheel p) (v : Batch M.N) : Atlas M (dims p) :=
  ⟨v, x.atlas.axis⟩

variable {D ι : Type} [AddCommGroup D] {x : Wheel p} {e : Edict M D ι} {θ : σ → ℚ →+ Entry I D}

theorem Wheel.lodge_licit [WheelLaw] (b : e.Basic) (h : x.Ok e θ)
    (t : e.Packet) (one : e.program.test.rank t = 1)
    (dj : ∀ᶠ i in e.st.U.f, Disjoint (t.val.box.use i) (x.atlas.whole i)) :
    (x.lodge t.val.box).Licit e t.val.tag θ ⊥ := by
  have k := WheelLaw.licit b h
  refine ⟨t.ok.toParcel,one,k.fee,k.axis,?_,k.disj,k.regions⟩
  let := Fintype.ofFinite σ
  intro a
  refine dj.mono fun i d => d.mono_right ?_
  intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hz⟩)


/-- Local variant of the twin dial lemma with variable origin. -/
private theorem lodgeTwin [TintLaw]
    {v o θ} : (x.lodge v).Licit e o θ ⊥ →
    ∀ {R : M.Revision} (q : Revisions p R),
      (∀ᶠ i in e.st.U.f, (M.R i).Covers (R i) (e.st.K i).tokens) →
      ∀ {a b} (f : bundle (dims p) a ⟶ bundle (dims p) b),
        ∀ᶠ i in e.st.U.f, ∀ j, ((x.lodge v).arrow f i j).Twin
          (((x.dye (pastels M R) q).lodge v).arrow f i j) := by
  intro r R q hu a b f
  filter_upwards [hu, r.inside] with i u inside j
  let F := (x.lodge v).frame i j
  let G := ((x.dye (pastels M R) q).lodge v).frame i j
  have y : F.clone (R i) = G :=
    congrArg (Atlas.Frame.mk (v i)) (funext fun k =>
      VaneAux.frame (x k i) ((p k).net.select i j) u ((inside j).axis k))
  exact VaneAux.arrow F G u (inside j) y rfl f

end PIT.Forge

namespace Emission.Years

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable {x : Years K T} {U : UFrame I} {F : Face} {m n : T.Records}

abbrev winds (F : Face) : F → ℚ →+ Entry I Idle := fun a => (F.rays a).path

theorem wind (o : Entry I Idle) :
    let u := (x.edict m U F).stencil o (winds F)
    u.Covers F.cone ∧ u.route.Enters F.cone F.cone := by
  intro u
  have ma : u.mat = (F.window F).mat := by
    have h := congrArg Stencil.mat
      (stencil_spokes (x := x) (U := U) (F := F) (m := m) (L := F.daylot 0))
    exact h
  have eq : u.route = Route.shift (-rc (qr u.origin)) := by
    rw [Stencil.route,ma,F.window_mat]
    change Route.comp _ (F.route F) = _
    simp
  have ct (a : F → ℝ) : rc a ∈ F.cone.ctube := by
    simpa [mem_ctube] using F.cone.zero_mem_ctube
  rw [Stencil.Covers,eq]
  refine ⟨fun z hz => ⟨_,add_mem_tube hz (ct (qr u.origin)),?_⟩,Route.enters_shift ?_⟩
  · simp
  · rw [← map_neg]; exact ct _


namespace Shunt
variable [Serre.Available.{0}] (k : x.Shunt U F m n)

theorem live_of {p q : k.B.test.Packet} (eq : q.val.tag = p.val.tag) (v) :
    k.B.roll.live v p → k.B.roll.live v q := by
  let l := fun tag => k.B.edict.head.Live ((k.B.context v).sheet.tag + tag)
  change l p.val.tag → l q.val.tag
  rw [eq]
  exact id

variable [Forge.WheelLaw] [GridLaw] {P : x.Buttons} {s : ℕ → ℕ}
variable {d d' : Deck U} {cap : ℕ}

theorem vane [TintLaw] [FullTest.BowLaw]
    (a : x.Age U P s d F m) (b : x.Age U P s d' F n)
    (h : Theme.Records.Augment U F m F n 1)
    (stocked : k.B.Stocked cap)
    (p : x.Eyelet U F m n) (one : k.B.test.rank p.left = 1) :
    k.Plays p := by
  let L := F.daylot s
  have ok : L.Ok F s := Face.daylot_ok (by rfl)
  obtain ⟨z,r,dj⟩ := a.freshWheel ok p.left.ok.toParcel.free.usage
  have r' := a.shift b h r ok
  let w := z.shift n
  let v := p.left.val.box
  let o := p.left.val.tag
  have c : (z.lodge v).Licit (x.edict m U F) o (winds F) ⊥ :=
    Forge.Wheel.lodge_licit a.basic r p.left one dj
  have c' : (w.lodge v).Licit (x.edict n U F) o (winds F) ⊥ :=
    Forge.Wheel.lodge_licit b.basic r' p.right one dj
  have j := c.ready a.basic
  have j' := c'.ready b.basic
  have g := wind (x := x) (U := U) (F := F) (m := m) o
  refine ⟨_,_,j.pencil,j'.pencil,
    ⟨stocked.high _ g.2,g.1,fun _ => rfl,?_⟩,bundle _ 0,?_⟩
  · intro x₁ x₂ f
    exact ⟨_,_,j.go f,j'.go f,⟨rfl,rfl,k.holds (j.packet x₁.level),
      k.holds (j.packet x₂.level),Forge.lodgeTwin c (x.colors P m L n) k.cover f⟩,rfl,rfl⟩
  · let q : x.Eyelet U F m n := ⟨j.packet 0,j'.ok 0⟩
    obtain ⟨aa,bb,x₁,x₂,t,i,u⟩ := FullTest.BowLaw.tied a b h
      p.left.ok q.left.ok p.right.ok q.right.ok c' rfl rfl
    refine ⟨_,_,i,u,⟨aa,bb,x₁,x₂,
      ⟨rfl,rfl,k.holds p.left,k.holds q.left,t.mono fun _ e _ => e⟩,rfl,rfl⟩,
      k.live_of ?_⟩
    change Atlas.tag o (winds F) 0 = o
    simp [Atlas.tag]


theorem matchStamp [FullTest.BowLaw] [TintLaw] [Pair.Illum.Gear.Gels]
    [DayLaw] [CanvasLaw] [CastLaw] [BookLaw] [SealLaw]
    (a : x.Age U P s d F m) (b : x.Age U P s d' F n)
    (h : Theme.Records.Augment U F m F n 1)
    (stamp : x.StampAE U F m n) :
    x.YStamp U F m n :=
  have k : x.Shunt U F m n :=
    ⟨a.includes b h,stamp,a.prod.toSetup,a.prod.toStocked.cast,b.prod.toStocked.cast⟩
  k.yStamp a.prod.valid b.prod.valid (fun c => (a.sale c b h).admit.at_here.shows)
    (k.vane a b h a.prod.toStocked)

end Shunt
end Emission.Years
end OAI.NumberTheory.Langlands.LatticeModifications
