module

public import Mathlib.CategoryTheory.CommSq
public import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Triangle

@[expose] public section
noncomputable section

/-!
# Finite cone lemma

A finite diagram of tiles has a comparison cone at any upper tempo.
The cone arrows are paths themselves. In particular, at vertices
of the same upper tempo, they are isomorphisms.

Pass to a joined family of palettes: a fresh one, and compatible
enlargements of all existing palettes containing the fresh one.
Take the cone stop at the upper tempo with fresh palette.
Connect each vertex by three tiles:
move to the upper regime, entering one's enlarged palette at the
same time; increase design there; and then invert the entry from
the fresh palette. Along a diagram edge, the comparison of these
routes triangulates directly.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Travel

open CategoryTheory Supply
open scoped Classical

variable {I : Type} {U : UFrame I}
variable {P N C : Type*} [Canvas P] [Preorder P] [Category* C]
variable {R : Realm U P N} {T : Tram N C}
variable {x y z : Stop U P N} {b c : P} {n : N}

namespace Tram.Valid

/-- Data for a vertex x to reach the apex z, via palette b. -/
structure Arm (R : Realm U P N) (z x : Stop U P N) (b : P) where
  u : Stop U P N
  w : Stop U P N
  pal : u.pal = b
  pal' : w.pal = b
  time : u.tempo = hybrid x.tempo z.tempo
  time' : w.tempo = z.tempo
  name : u.name = z.name + (2*x.name + 1)
  name' : w.name = z.name + (2*x.name + 2)
  m : N
  n : N
  k : N
  first : R.Tile x u m
  second : R.Tile u w n
  last : R.Tile z w k

variable (v : T.Valid R)
include v

private theorem room (hx : R.Apt x) (hz : R.Apt z)
    (t : x.tempo ≤ z.tempo) (pb : R.pal b) (px : x.pal ≤ b) (pz : z.pal ≤ b) :
    Nonempty (Arm R z x b) := by
  obtain ⟨p,hp⟩ := v.valid.has_stop pb (v.valid.mix hx.in_time hz.in_time t)
    (z.name + (2*x.name + 1))
  obtain ⟨q,hq⟩ := v.valid.has_stop pb hz.in_time (z.name + (2*x.name + 2))
  have sx := (v.valid.tempo hx.in_time).separated
  have sz := (v.valid.tempo hz.in_time).separated
  obtain ⟨m,hm⟩ := v.valid.has_tile ⟨hx,hp, ⟨⟨le_rfl,t.2⟩,sx⟩,px,
    show x.name ≠ z.name + (2*x.name + 1) by omega⟩
  obtain ⟨n,hn⟩ := v.valid.has_tile ⟨hp,hq, ⟨⟨t.1,le_rfl⟩,sz⟩,le_rfl,
    show z.name + (2*x.name + 1) ≠ z.name + (2*x.name + 2) by omega⟩
  obtain ⟨k,hk⟩ := v.valid.has_tile ⟨hz,hq, ⟨le_rfl,sz⟩,pz,
    show z.name ≠ z.name + (2*x.name + 2) by omega⟩
  exact ⟨⟨⟨_, _, _, p⟩, ⟨b,z.tempo,z.name + (2*x.name + 2),q⟩, rfl,rfl,rfl,rfl,rfl,rfl,m,n,k,hm,hn,hk⟩⟩

private theorem last_iso (a : Arm R z x b) : IsIso (T.direct z a.w a.k) :=
  v.direct_iso a.last (le_of_eq a.time')

private def armArrow (a : Arm R z x b) : T.atStop x ⟶ T.atStop z :=
  haveI := last_iso v a
  T.direct x a.u a.m ≫ T.direct a.u a.w a.n ≫ inv (T.direct z a.w a.k)

private theorem armRoad (a : Arm R z x b) :
    T.Road R x z (armArrow v a) := by
  have := last_iso v a
  exact .trans (.edge a.first) (.trans (.edge a.second) (.symm a.time'.symm (.edge a.last)))

private theorem armIso (a : Arm R z x b) (t : x.tempo = z.tempo) :
    IsIso (armArrow v a) := by
  have tu : a.u.tempo = z.tempo := by rw [a.time,t]; rfl
  have := v.direct_iso a.first (le_of_eq (tu.trans t.symm))
  have := v.direct_iso a.second (le_of_eq (a.time'.trans tu.symm))
  unfold armArrow
  infer_instance

private theorem compare_arms (a : Arm R z x b) (d : Arm R z y c) (bc : b ≤ c)
    (fresh : x.name ≤ z.name) (h : R.Tile x y n) :
    T.direct x y n ≫ armArrow v d = armArrow v a := by
  have ne := h.ne
  -- diagonal from x to d.u
  obtain ⟨m₁,h₁⟩ := v.valid.has_tile ⟨h.src, d.first.tgt,
    ⟨h.step.1.trans d.first.step.1, by rw [d.time]; exact h.step.2⟩,
    h.pal.trans d.first.pal, by rw [d.name]; omega⟩
  -- upper regime
  obtain ⟨m₂,h₂⟩ := v.valid.has_tile ⟨a.first.tgt,d.first.tgt,
    ⟨by rw [a.time,d.time]; exact ⟨h.step.1.1,le_rfl⟩, by
      have := (v.valid.tempo d.first.tgt.in_time).separated
      rw [d.time] at this; rw [d.time,a.time]; exact this⟩,
    by rwa [a.pal,d.pal], by rw [a.name,d.name]; omega⟩
  -- diagonal from a.u to d.w
  obtain ⟨m₃,h₃⟩ := v.valid.has_tile ⟨a.first.tgt,d.last.tgt,
    by rw [d.time',← a.time']; exact a.second.step,
    by rwa [a.pal,d.pal'], by rw [a.name,d.name']; omega⟩
  -- final
  obtain ⟨m₄,h₄⟩ := v.valid.has_tile ⟨a.last.tgt,d.last.tgt,
    by rw [a.time']; exact d.last.step,
    by rwa [a.pal',d.pal'], by rw [a.name',d.name']; omega⟩
  -- square with inverse last
  have := last_iso v d
  have := last_iso v a
  have sq : T.direct a.w d.w m₄ ≫ inv (T.direct z d.w d.k) =
      inv (T.direct z a.w a.k) := by
    apply (cancel_epi (T.direct z a.w a.k)).1
    rw [← Category.assoc,v.triangle a.last h₄ d.last, IsIso.hom_inv_id,IsIso.hom_inv_id]
  unfold armArrow
  rw [← Category.assoc, v.triangle h d.first h₁, ← v.triangle a.first h₂ h₁,
    Category.assoc, ← Category.assoc (T.direct a.u ..), v.triangle h₂ d.second h₃,
    ← v.triangle a.second h₄ h₃, Category.assoc, sq]

/-- Cone apex z of a finite set S, with arrows to z
compatible with every tile edge. -/
theorem cone (S : Finset (Stop U P N)) (ne : S.Nonempty)
    {t} (time : R.time t)
    (good : ∀ x ∈ S, R.Apt x ∧ x.tempo ≤ t) :
    ∃ z, ∃ w : ∀ x, T.atStop x ⟶ T.atStop z, z.tempo = t ∧
      (∀ x ∈ S, T.Road R x z (w x) ∧ (x.tempo = t → IsIso (w x))) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ n, R.Tile x y n → T.direct x y n ≫ w y = w x) := by
  obtain ⟨a,b,ha,pal,mono⟩ :=
    v.valid.joined (S.image Stop.pal) (ne.image _) (by
      intro _ h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact (good _ hx).1.pal)
  obtain ⟨data,hz⟩ := v.valid.has_stop ha time (S.sup Stop.name)
  let z : Stop U P N := ⟨a,t,S.sup Stop.name,data⟩
  let arms (x : Stop U P N) (hx : x ∈ S) : Arm R z x (b x.pal) :=
    let h := pal _ (Finset.mem_image_of_mem _ hx)
    Classical.choice (room v (good _ hx).1 hz (good _ hx).2 h.1 h.2.1 h.2.2)
  refine ⟨z, fun x => if hx : x ∈ S then armArrow v (arms x hx) else T.fallback x z, rfl, ?_, ?_⟩
  · intro x hx
    simp only [dite_eq_left hx]
    exact ⟨armRoad v _, armIso v (arms x hx)⟩
  · intro x hx y hy n h
    simp only [dite_eq_left hx,dite_eq_left hy]
    exact compare_arms v _ _
      (mono (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy) h.pal)
      (Finset.le_sup (f := Stop.name) hx) h

theorem road (hx : R.Apt x) (hy : R.Apt y) (le : x.tempo ≤ y.tempo) :
    T.Road R x y (T.travel R x y) := by
  obtain ⟨z,w,t,p,_⟩ := v.cone {x,y} (by simp) hy.in_time (by
    simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨⟨hx,le⟩,⟨hy,le_rfl⟩⟩)
  have := (p y (by simp)).2 rfl
  unfold travel
  apply Classical.epsilon_spec
  exact ⟨_, (p x (by simp)).1.trans (.symm t.symm (p y (by simp)).1)⟩

omit v in
private theorem finite {f} (h : T.Road R x y f) :
    ∃ S : Finset (Stop U P N), x ∈ S ∧ y ∈ S ∧
      (∀ a ∈ S, R.Apt a ∧ a.tempo ≤ y.tempo) ∧
      ∀ z, ∀ w : ∀ a, T.atStop a ⟶ z,
        (∀ a ∈ S, ∀ b ∈ S, ∀ n, R.Tile a b n → T.direct a b n ≫ w b = w a) →
        f ≫ w y = w x := by
  induction h with
  | @edge x y n e =>
    refine ⟨{x,y}, by simp, by simp, ?_, ?_⟩
    · simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      exact ⟨⟨e.src,e.step.1⟩,⟨e.tgt,le_rfl⟩⟩
    · exact fun _ _ hw => hw _ (by simp) _ (by simp) _ e
  | @refl x hx =>
    exact ⟨{x}, by simp, by simp, by simp [hx], fun _ _ _ => Category.id_comp _⟩
  | symm e _ ih =>
    obtain ⟨S,hx,hy,p,r⟩ := ih
    refine ⟨S,hy,hx,by rwa [e], ?_⟩
    intro z w hw
    rw [← r z w hw, IsIso.inv_hom_id_assoc]
  | trans _ _ ih jk =>
    obtain ⟨S,hx,hy,p,r⟩ := ih
    obtain ⟨S',hy',hz,p',r'⟩ := jk
    refine ⟨S ∪ S', Finset.mem_union_left _ hx, Finset.mem_union_right _ hz, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with h | h
      · exact ⟨(p a h).1,(p a h).2.trans (p' _ hy').2⟩
      · exact p' a h
    · intro z w hw
      rw [Category.assoc, r' z w (fun a ha b hb =>
        hw a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb))]
      exact r z w (fun a ha b hb =>
        hw a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb))

theorem unique {f g} (h : T.Road R x y f) (k : T.Road R x y g) : f = g := by
  obtain ⟨S,_,hy,p,r⟩ := finite h
  obtain ⟨S',_,_,p',r'⟩ := finite k
  have hy' := Finset.mem_union_left S' hy
  obtain ⟨z,w,_,hw,e⟩ := v.cone (S ∪ S') ⟨_,hy'⟩ (p y hy).1.in_time (by
    intro a ha
    exact (Finset.mem_union.mp ha).elim (p a) (p' a))
  have := (hw y hy').2 rfl
  apply (cancel_mono (w y)).1
  rw [r _ w (fun a ha b hb => e a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb)),
      r' _ w (fun a ha b hb => e a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb))]

end Tram.Valid

end OAI.NumberTheory.Langlands.LatticeModifications.Travel

/-!
# Horizontal travel API

Definitions in `Travel.Defs`. Main lemmas:
* `Tram.Valid.travel_eq`: travel realized on one tile
* `Tram.Valid.travel_comp`: composes over increasing tempos
* `Tram.Valid.travel_iso`: same-tempo equivalence
* `Tram.Valid.travel_mono`: independent of domain restriction
* `Tram.Valid.travel_sq`: prism square rule by realizing two tiles
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Travel

open CategoryTheory Supply
open scoped Classical

variable {I : Type} {U : UFrame I}
variable {P N C : Type*} [Canvas P] [Preorder P] [Category* C]
variable {R : Realm U P N} {T : Tram N C}
variable {x y z : Stop U P N} {b c : P} {n : N}

namespace Realm

/-- Comparison of domains. -/
structure Sub (R R' : Realm U P N) : Prop where
  station : ∀ {d p m}, R.Station d p m → R'.Station d p m
  agree : ∀ {d m n}, R.agree d m n → R'.agree d m n

variable {R' : Realm U P N}

theorem Sub.apt (h : R.Sub R') (hx : R.Apt x) : R'.Apt x := h.station hx

theorem Sub.tile (h : R.Sub R') (g : R.Tile x y n) : R'.Tile x y n :=
  ⟨⟨h.apt g.src,h.apt g.tgt,g.step,g.pal,g.ne⟩, h.station g.station,
    h.agree g.agree₁, h.agree g.agree₂⟩

namespace Valid
variable (v : R.Valid)
include v

/-- Through a prescribed palette and fresh name at the hybrid tempo.
In particular can move forward in two steps even with a name collision. -/
theorem via_hybrid (hx : R.Apt x) (hy : R.Apt y) (t : x.tempo ≤ y.tempo)
    (pb : R.pal b) (px : x.pal ≤ b) (py : b ≤ y.pal)
    {k} (nx : x.name ≠ k) (ny : k ≠ y.name) :
    ∃ m n₁ n₂, R.Tile x ⟨b, hybrid x.tempo y.tempo,k,m⟩ n₁ ∧
               R.Tile ⟨b, hybrid x.tempo y.tempo,k,m⟩ y n₂ := by
  obtain ⟨m,hm⟩ := v.has_stop pb (v.mix hx.in_time hy.in_time t) k
  obtain ⟨n₁,h₁⟩ := v.has_tile
    ⟨hx,hm, ⟨⟨le_rfl,t.2⟩, (v.tempo hx.in_time).separated⟩,px,nx⟩
  obtain ⟨n₂,h₂⟩ := v.has_tile
    ⟨hm,hy, ⟨⟨t.1,le_rfl⟩, (v.tempo hy.in_time).separated⟩,py,ny⟩
  exact ⟨_,_,_,h₁,h₂⟩

/-- To a common upper palette at the same tempo. -/
theorem mixer (hx : R.Apt x) (hy : R.Apt y) (t : x.tempo = y.tempo)
    (pb : R.pal b) (px : x.pal ≤ b) (py : y.pal ≤ b)
    {k} (nx : x.name ≠ k) (ny : y.name ≠ k) :
    ∃ m n₁ n₂, R.Tile x ⟨b,x.tempo,k,m⟩ n₁ ∧ R.Tile y ⟨b,x.tempo,k,m⟩ n₂ := by
  obtain ⟨m,hm⟩ := v.has_stop pb hx.in_time k
  have step : x.tempo.Step x.tempo := ⟨le_rfl,(v.tempo hx.in_time).separated⟩
  obtain ⟨n₁,h₁⟩ := v.has_tile ⟨hx,hm,step,px,nx⟩
  obtain ⟨n₂,h₂⟩ := v.has_tile ⟨hy,hm,by rw [← t]; exact step,py,ny⟩
  exact ⟨_,_,_,h₁,h₂⟩

end Valid
end Realm

namespace Tram

theorem Road.mono {f} (p : T.Road R x y f) {R'} (h : R.Sub R') : T.Road R' x y f := by
  induction p with
  | edge e => exact .edge (h.tile e)
  | refl hx => exact .refl (h.apt hx)
  | symm e _ ih => exact .symm e ih
  | trans _ _ ih ik => exact .trans ih ik

namespace Valid

variable (v : T.Valid R)
include v

theorem travel_eq (h : R.Tile x y n) : T.travel R x y = T.direct x y n :=
  v.unique (v.road h.src h.tgt h.step.1) (.edge h)

theorem travel_id (hx : R.Apt x) : T.travel R x x = 𝟙 _ :=
  v.unique (v.road hx hx le_rfl) (.refl hx)

@[reassoc]
theorem travel_comp (hx : R.Apt x) (hy : R.Apt y) (hz : R.Apt z)
    (s : x.tempo ≤ y.tempo) (t : y.tempo ≤ z.tempo) :
    T.travel R x y ≫ T.travel R y z = T.travel R x z :=
  v.unique (.trans (v.road hx hy s) (v.road hy hz t)) (v.road hx hz (s.trans t))

theorem travel_iso (hx : R.Apt x) (hy : R.Apt y) (t : x.tempo = y.tempo) :
    IsIso (T.travel R x y) :=
  ⟨_, (v.travel_comp hx hy hx t.le t.ge).trans (v.travel_id hx),
    (v.travel_comp hy hx hy t.ge t.le).trans (v.travel_id hy)⟩

theorem travel_inv (hx : R.Apt x) (hy : R.Apt y) (t : x.tempo = y.tempo) :
    letI := v.travel_iso hx hy t
    inv (T.travel R x y) = T.travel R y x := by
  have := v.travel_iso hx hy t
  exact v.unique (.symm t (v.road hx hy t.le)) (v.road hy hx t.ge)

theorem travel_mono {R'} (v' : T.Valid R') (h : R.Sub R') (hx : R.Apt x) (hy : R.Apt y)
    (t : x.tempo ≤ y.tempo) :
    T.travel R x y = T.travel R' x y :=
  v'.unique ((v.road hx hy t).mono h) (v'.road (h.apt hx) (h.apt hy) t)

variable {I' : Type} {U' : UFrame I'}
variable {P' N' : Type*} [Canvas P'] [Preorder P']
variable {R' : Realm U' P' N'} {T' : Tram N' C} (v' : T'.Valid R')
variable {x' y' z' : Stop U' P' N'} {n' : N'}
variable {f : T.atStop x ⟶ T'.atStop x'} {g : T.atStop y ⟶ T'.atStop y'}
include v'

omit v v' in
private theorem inv_sq {W X Y Z : C} {u : W ⟶ X} {v : Y ⟶ Z} [IsIso u] [IsIso v]
    {f : W ⟶ Y} {g : X ⟶ Z} (h : CommSq u f g v) :
    CommSq (inv u) g f (inv v) :=
  CommSq.horiz_inv (f := asIso u) (i := asIso v) h

/-- Prism for one tile: two inclusions and one entry. -/
theorem travel_sq (h : R.Tile x y n) (h' : R'.Tile x' y' n')
    (u : T.obj x.face n ⟶ T'.obj x'.face n')
    (r : T.obj x.face y.data ⟶ T'.obj x'.face y'.data)
    (a : CommSq (T.incl x.face x.data n) f u (T'.incl x'.face x'.data n'))
    (b : CommSq (T.incl x.face y.data n) r u (T'.incl x'.face y'.data n'))
    (c : CommSq (T.enter x.face y.face y.data) r g (T'.enter x'.face y'.face y'.data)) :
    CommSq (T.travel R x y) f g (T'.travel R' x' y') := by
  have e := v.tile_tgt_iso h
  have e' := v'.tile_tgt_iso h'
  rw [v.travel_eq h,v'.travel_eq h',direct,direct,back_eq e,back_eq e']
  exact a.horiz_comp ((inv_sq b).horiz_comp c)

theorem travel_sq_comp
    (hx : R.Apt x) (hy : R.Apt y) (hz : R.Apt z)
    (s : x.tempo ≤ y.tempo) (t : y.tempo ≤ z.tempo)
    (hx' : R'.Apt x') (hy' : R'.Apt y') (hz' : R'.Apt z')
    (s' : x'.tempo ≤ y'.tempo) (t' : y'.tempo ≤ z'.tempo)
    {h : T.atStop z ⟶ T'.atStop z'}
    (a : CommSq (T.travel R x y) f g (T'.travel R' x' y'))
    (b : CommSq (T.travel R y z) g h (T'.travel R' y' z')) :
    CommSq (T.travel R x z) f h (T'.travel R' x' z') := by
  rw [← v.travel_comp hx hy hz s t, ← v'.travel_comp hx' hy' hz' s' t']
  exact a.horiz_comp b

theorem travel_sq_rev
    (hx : R.Apt x) (hy : R.Apt y) (t : x.tempo = y.tempo)
    (hx' : R'.Apt x') (hy' : R'.Apt y') (t' : x'.tempo = y'.tempo)
    (a : CommSq (T.travel R x y) f g (T'.travel R' x' y')) :
    CommSq (T.travel R y x) g f (T'.travel R' y' x') := by
  have := v.travel_iso hx hy t
  have := v'.travel_iso hx' hy' t'
  rw [← v.travel_inv hx hy t, ← v'.travel_inv hx' hy' t']
  exact inv_sq a

end Valid
end Tram
end OAI.NumberTheory.Langlands.LatticeModifications.Travel
