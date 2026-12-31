module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Motion
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Swivel
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Punch
public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Leaf
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Switch
public import OAI.NumberTheory.Langlands.Stock.Inert
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Dive
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Oyster
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Rally
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Row
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GalleryWash
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.EchoDuel
import OAI.NumberTheory.Langlands.LatticeModifications.DykeSpring
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Kernels under singleton restriction

Two interfaces for face narrowing inside a *fixed* era record:

* `PairLeaf.punch`: pass the punch test at the same widths (not just high up).
* `Slide.kernel`: kernel reading along promotion using the asynchronous range,
  on any smaller faces inside the ambient pair.  Applies also with one promo
  and the other side unchanged (via `Slide.refl`); helpers at the end read
  off the whiskered kernel equality required to compare deals along an arch.

Mechanism: each operand stays a unit-mass swell on enlarging the face, possibly
with **different marker**.  We can run the switching and punch arguments at
the larger station directly.  For the punch argument we use Coast to travel
to a possibly unrelated pearl there; for promotion we use instead the
traversal built into the viewer change, since we need this specific active
isomorphism to read the kernel.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

open Emission Supply PIT Cuisine DG Stereo Cuisine.Tide Pair Pair.Illum
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}

set_option autoImplicit false

variable [Serre.Available.{0}]
  {p : (f.years I).Buttons} {s : ℕ → ℕ} {t : Twin}
  {F F' F'' G G' : Face}
  {Z : Type} [GeneralizedBooleanAlgebra Z]
  {r : Recipe U (f.lamp m) Z} {wide fee}

private lemma path_to_plate [Coast] (pr : Primed U p s F m)
    {a : Slate f U m} {w y d} (h : Swell (f.press m) (m.station U F) w a.box y d 1) :
    ∃ (x : Pearl f U m F), ∃ α, x.fare = w ∧ Slate.Skates F True w x.slate a α := by
  obtain ⟨x,rfl,-⟩ := oyster pr h.white
  obtain ⟨i,path⟩ := pr.punt x.wave h
  refine ⟨x,x.slate.changeOf a i,rfl,?_⟩
  rw [Slate.Skates, Slate.meal_of]
  exact path

theorem PairLeaf.punch [Coast] {t' : Twin} (L : PairLeaf t' t)
    (re : Ready U p s t m) (hi : f.W.Inert) (e : Echo U f.W)
    (good : r.Good (m.station U t.face) wide fee)
    (sw : Switching (m.station U t.face) t r wide)
    (pu : Punch t U m r wide) :
    Punch t' U m r wide := by
  intro x y w joint z k hk
  obtain ⟨a,α,i,ix⟩ := path_to_plate re.l (a:=x.slate) (L.left.swell x.wave)
  obtain ⟨b,β,j,iy⟩ := path_to_plate re.r (a:=y.slate) (L.right.swell y.wave)
  have h := Pearl.joint re a b
  have w' : wide (a.fare + b.fare) := by rwa [i,j]
  have h' := L.whole.swell joint
  rw [← i, ← j] at hk h'
  rw [← i] at ix
  rw [← j] at iy
  have so := Soak.crop (soaks e hi good) (Slate.splits re ix.start iy.start).poses w' h z
  have po : Tidepool t r wide True := ⟨sw,fun _ => stamina re⟩
  have sv := Slate.skateSwivel e re po w' ix iy ⟨_,_,_,h⟩ ⟨_,_,_,h'⟩ z
  unfold Slate.pairInk at sv
  rw [← so, ← hk] at sv
  exact sv.credit (echoLatch e hi) (echoDuel e) (pu a b w' h z _ so)

lemma Leaf.skate (L : Leaf F G) {a b : Slate f U m} {α : a.Change b}
    {firm : Prop} {w : Qty} (h : Slate.Skates F firm w a b α) :
    Slate.Skates G False w a b α := by
  apply h.change
  rintro _ _ ha hb _ ⟨_,e,-⟩
  exact .edge (L.swarm ha) (L.swarm hb) ⟨_,e,False.elim⟩

private lemma plain_skate {a b : Slate f U m} {α : a.Change b} {firm : Prop} {w : Qty}
    (h : Slate.UpTo F firm w a b α) : Slate.Skates F firm w a b α := by
  have t : climbs (f.years I) m m U a.box := Filter.Eventually.of_forall (fun _ => rfl)
  have id : (climb t).symm = .refl _ := by
    apply IsoA.ext
    simp only [climb, ULPlan.rankedJump, IsoA.symm_hom, ULPlan.jump_self]
    exact ULPlan.totalMap_aid _ _
  simpa only [id, IsoA.refl_trans] using! h t

variable [Db.Law] {c c' c'' d d' : Seal.Mode}
  {a : (f.bare U F m c).Scope} {a' : (f.bare U F' m c').Scope}
  {a'' : (f.bare U F'' m c'').Scope}

/-- A criterion for reading a kernel: the change of wire skates in the ambient face. -/
structure Slide (p : (f.years I).Buttons) (s : ℕ → ℕ) (G : Face)
    (x : StarFinder f U F m c) (i : a.Eye)
    (x' : StarFinder f U F' m c') (i' : a'.Eye)
    (α : (x.foot i).Change (x'.foot i')) : Prop where
  source : Primed U p s F m
  target : Primed U p s F' m
  small : Leaf F G
  small' : Leaf F' G
  eq : i.w = i'.w
  skate : Slate.Skates G False i.w (x.foot i) (x'.foot i') α

lemma Slide.refl (h : Primed U p s F m) (L : Leaf F G)
    (x : StarFinder f U F m c) (i : a.Eye) :
    Slide p s G x i x i (.refl _) :=
  ⟨h,h,L,L,rfl,L.skate (Slate.Skates.refl (x.focus.clicks h i i.ok.live).floats)⟩

variable {x : StarFinder f U F m c} {i : a.Eye}
  {x' : StarFinder f U F' m c'} {i' : a'.Eye}
  {α : (x.foot i).Change (x'.foot i')}

lemma Slide.symm (h : Slide p s G x i x' i' α) :
    Slide p s G x' i' x i α.symm :=
  ⟨h.target,h.source,h.small',h.small,h.eq.symm,by rw [← h.eq]; exact h.skate.symm⟩

lemma Slide.trans (h : Slide p s G x i x' i' α)
    {x'' : StarFinder f U F'' m c''} {i'' : a''.Eye} {β}
    (k : Slide p s G x' i' x'' i'' β) :
    Slide p s G x i x'' i'' (α.trans β) :=
  ⟨h.source,k.target,h.small,k.small',h.eq.trans k.eq,
    h.skate.trans (by rw [h.eq]; exact k.skate)⟩

/-- Use with a `Crossing.Traverse` in which both records are (definitionally) `m`. -/
lemma Slide.traverse (pr : Primed U p s F m) (pr' : Primed U p s F' m)
    (L : Leaf F G) (L' : Leaf F' G)
    {w : Qty} (e : i.w = w) (e' : i'.w = w) {firm : Prop}
    (h : ∃ k : (f.bare U F m c).all.Eye, k.w = w ∧
      ∃ γ β, Slate.Skates F firm w (x.foot i) (x.foot k) γ ∧
        Slate.UpTo F' firm w (x.foot k) (x'.foot i') β ∧
        α = γ.trans β) :
    Slide p s G x i x' i' α := by
  subst w
  obtain ⟨k, -, γ, β, j, j', rfl⟩ := h
  exact ⟨pr,pr',L,L',e'.symm,(L.skate j).trans (L'.skate (plain_skate j'))⟩

variable {b : (f.bare U G m d).Scope} {b' : (f.bare U G' m d').Scope}
  {y : StarFinder f U G m d} {j : b.Eye}
  {y' : StarFinder f U G' m d'} {j' : b'.Eye}
  {β : (y.foot j).Change (y'.foot j')}

private lemma mixed_pulse (pr : Primed U p s F m) (ps : Primed U p s G m)
    (re : Ready U p s t m)
    (L : Leaf F t.fx) (R : Leaf G t.fy) :
    (x.foot i).Pulses (y.foot j) t.face (i.w + j.w) := by
  have graft : F.Graft G (F ∪ G) :=
    ⟨by rw [L.slots,R.slots,re.good.left,re.good.right]; simp [re.good.ne], rfl⟩
  have both : Leaf (F ∪ G) t.face := by
    refine ⟨Finset.union_subset_union L.sub R.sub,?_⟩
    unfold Twin.face Face.slots
    rw [Finset.image_union, Finset.image_union]
    exact congrArg₂ _ L.slots R.slots
  obtain ⟨_,h⟩ := x.focus.clicks pr i i.ok.live
  obtain ⟨_,k⟩ := y.focus.clicks ps j j.ok.live
  exact ⟨_,_,_,both.swell ((graft.sync m U).swell h k)⟩

omit [GeneralizedBooleanAlgebra Z] in
private lemma shot_kernel (z : Z) :
    (x.lens.shot i).kernel (y.lens.shot j) r z =
      (x.foot i).frame (y.foot j) r (i.w + j.w) z := by
  change (aid _ ⊗ₐ aid _).pull _ = _
  rw [tMap_aid, Mor.aid_pull]

theorem Slide.kernel (h : Slide p s t.fx x i x' i' α) (k : Slide p s t.fy y j y' j' β)
    (re : Ready U p s t m) (hi : f.W.Inert) (e : Echo U f.W)
    (good : r.Good (m.station U t.face) wide fee)
    (sw : Async (m.station U t.face) t r wide)
    (w : wide (i.w + j.w)) (z : Z) :
    Swivel e.d α β
      ((f.see U).sub ((x.lens.shot i).kernel (y.lens.shot j) r z))
      ((f.see U).sub ((x'.lens.shot i').kernel (y'.lens.shot j') r z)) := by
  have a : (x.foot i).Pulses (y.foot j) t.face (i.w + j.w) :=
    mixed_pulse h.source k.source re h.small k.small
  have b : (x'.foot i').Pulses (y'.foot j') t.face (i.w + j.w) := by
    rw [h.eq,k.eq]
    exact mixed_pulse h.target k.target re h.small' k.small'
  have sv := Slate.skateSwivel e re ⟨sw,False.elim⟩ w h.skate k.skate a b z
  obtain ⟨_,_,_,a⟩ := a
  obtain ⟨_,_,_,b⟩ := b
  have so : Soak t.face r wide := soaks e hi good
  rw [shot_kernel,shot_kernel,← h.eq,← k.eq,
    so.crop (Slate.splits re h.skate.start k.skate.start).poses w a z,
    so.crop (Slate.splits re h.skate.stop k.skate.stop).poses w b z]
  exact sv

end OAI.NumberTheory.Langlands.LatticeModifications.Single

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair
open scoped Ac

/-! Output format for matching active changes along an arch.
    Also offered with a viewer rotation (`_move`). -/

variable {S E : Ac.{0}} [Tensor S] [Abel E]
  {F : AF S E} {A : Active F} {T : Store} {d : Stored T A}
  {X X' Y Y' : S} {α : IsoA (F X) (F X')} {β : IsoA (F Y) (F Y')}
  {u : Sb (F (X ⊗ₒ Y))} {v : Sb (F (X' ⊗ₒ Y))}

lemma Swivel.left_pull_move (h : Swivel d α (.refl _) u v) (m : T.Move) :
    u = (A.wr (d.move m α.hom) Y).pull v := by
  have eq : (A.wr (d.move m α.hom) Y).push u = v := by simpa using h.across m 1
  rw [← eq]
  exact ((A.wrIso (d.moveIso m α) Y).hom_isIso.monic.pull_push _).symm

lemma Swivel.left_pull (h : Swivel d α (.refl _) u v) :
    u = (A.wr α.hom Y).pull v := by
  simpa only [Stored.move_one] using h.left_pull_move 1

variable [Abel S] {p : Sb (X ⊗ₒ Y)} {q : Sb (X ⊗ₒ Y')}

lemma Swivel.right_swap_pull_move (h : Swivel d (.refl _) β (F.sub p) (F.sub q)) (m : T.Move) :
    F.sub ((tBraid _ _).hom.pull p) =
      (A.wr (d.move m β.hom) X).pull (F.sub ((tBraid _ _).hom.pull q)) := by
  rw [IsoA.pull_eq_push, tBraid_inv,
    F.sub_push_of_monic (tBraid _ _).hom_isIso.monic,
    IsoA.pull_eq_push (tBraid ..), tBraid_inv,
    F.sub_push_of_monic (tBraid _ _).hom_isIso.monic]
  exact h.swap.left_pull_move m

lemma Swivel.right_swap_pull (h : Swivel d (.refl _) β (F.sub p) (F.sub q)) :
    F.sub ((tBraid _ _).hom.pull p) =
      (A.wr β.hom X).pull (F.sub ((tBraid _ _).hom.pull q)) := by
  simpa only [Stored.move_one] using h.right_swap_pull_move 1

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
