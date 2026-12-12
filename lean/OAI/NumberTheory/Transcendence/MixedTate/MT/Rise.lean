module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.Scene

/-!
# Spreading mixed objects from pure grades

Suppose we're given a limit scene, with a directed supply of
finite-stage scenes mapping in. Assume one-range vanishing on the
stages and that pure Tate Hom's lift from the stages. Then mixed
objects also lift. This lets us use continuity results restricted
to the simplest K-type groups.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open CategoryTheory Category Limits Preadditive ZeroObject Triangulated

universe v

section

variable {C D : Type*} [Category* C] [Category* D]
  {W X Y Z U V : C}

/-- Isomorphic arrows. -/
def Copy (f : W ⟶ X) (g : Y ⟶ Z) : Prop :=
  ∃ (e : W ≅ Y) (d : X ≅ Z), f ≫ d.hom = e.hom ≫ g

namespace Copy

variable {f : W ⟶ X} {g : Y ⟶ Z} {h : U ⟶ V}

theorem refl (f : W ⟶ X) : Copy f f := ⟨Iso.refl _, Iso.refl _, by simp⟩

theorem symm (c : Copy f g) : Copy g f := by
  obtain ⟨e, d, c⟩ := c
  exact ⟨e.symm, d.symm, by rw [← cancel_mono d.hom, assoc, Iso.symm_hom, Iso.symm_hom,
    d.inv_hom_id, comp_id, assoc, c, e.inv_hom_id_assoc]⟩

theorem trans (a : Copy f g) (b : Copy g h) : Copy f h := by
  obtain ⟨e, d, a⟩ := a
  obtain ⟨r, s, b⟩ := b
  exact ⟨e ≪≫ r, d ≪≫ s, by rw [Iso.trans_hom, Iso.trans_hom, ← assoc, a, assoc, b, assoc]⟩

theorem map (a : Copy f g) (F : C ⥤ D) : Copy (F.map f) (F.map g) := by
  obtain ⟨e, d, a⟩ := a
  exact ⟨F.mapIso e, F.mapIso d, by simp only [Functor.mapIso_hom, ← F.map_comp, a]⟩

theorem iso (f : W ⟶ X) (e : W ≅ Y) (d : X ≅ Z) :
    Copy f (e.inv ≫ f ≫ d.hom) := ⟨e, d, by rw [e.hom_inv_id_assoc]⟩

theorem exists_left (g : Y ⟶ Z) (e : W ≅ Y) (d : X ≅ Z) :
    ∃ f : W ⟶ X, Copy f g := ⟨_, (iso g e.symm d.symm).symm⟩

theorem nat {F F' : C ⥤ D} (e : F ≅ F') (f : W ⟶ X) :
    Copy (F.map f) (F'.map f) :=
  ⟨e.app _, e.app _, e.hom.naturality f⟩

theorem zero [HasZeroMorphisms C] (a : Copy f g) (z : f = 0) : g = 0 := by
  obtain ⟨e, d, c⟩ := a
  rw [← cancel_epi e.hom, ← c, z, zero_comp, comp_zero]

theorem isIso (a : Copy f g) (i : IsIso f) : IsIso g := by
  obtain ⟨e, d, c⟩ := a
  have : g = e.inv ≫ f ≫ d.hom := by rw [c, e.inv_hom_id_assoc]
  rw [this]; infer_instance

theorem scalar [Preadditive C] [Linear ℚ C] {f f' : W ⟶ X}
    (c : Copy f f') (a : dim W W ≤ 1) (b : dim X X ≤ 1) :
    ∃ q : ℚ, f' = q • f := by
  obtain ⟨e, d, c⟩ := c
  obtain ⟨r, er⟩ := end_scalar a e.inv
  obtain ⟨s, es⟩ := end_scalar b d.hom
  have t : f' = e.inv ≫ f ≫ d.hom := by rw [c, e.inv_hom_id_assoc]
  exact ⟨r*s, by rw [t, er, es, Linear.smul_comp, id_comp, Linear.comp_smul, comp_id, mul_smul]⟩

end Copy
end

namespace Scene

variable {A B C : Scene}

structure Carries (A B : Scene) (F : A.C ⥤ B.C) : Prop where
  pairs : Pairs F
  pole : ∀ ⦃X a i⦄, A.Pole X a i → B.Pole (F.obj X) a i

theorem Carries.comp {F : A.C ⥤ B.C} {G : B.C ⥤ C.C}
    (f : Carries A B F) (g : Carries B C G) : Carries A C (F ⋙ G) :=
  ⟨fun _ _ _ _ _ p => g.pairs (f.pairs p), fun _ _ _ x => g.pole (f.pole x)⟩

theorem Carries.heart {F : A.C ⥤ B.C} {X : A.C}
    (f : Carries A B F) (x : A.heart X) : B.heart (F.obj X) :=
  x.map f.pairs fun a _ => (f.pole (A.line a)).heart

/-- A supply of stages mapping to a scene. -/
structure Family (A : Scene.{v}) (J : Type*) where
  src : J → Scene.{v}
  F (j : J) : (src j).C ⥤ A.C
  [additive (j) : (F j).Additive]

namespace Family

attribute [instance] additive

variable {J : Type*}

/-- Any going-up functor will do, no coherence required. -/
structure Bridge (S : Family A J) (j k : J) where
  G : (S.src j).C ⥤ (S.src k).C
  carries : Carries _ _ G
  e : S.F j ≅ G ⋙ S.F k

namespace Bridge

variable {S : Family A J} {j k l : J} (α : S.Bridge j k)
  {X Y Z : (S.src j).C}

def refl (S : Family A J) (j : J) : S.Bridge j j where
  G := 𝟭 _
  carries := ⟨fun _ _ _ _ _ t => t, fun _ _ _ x => x⟩
  e := (Functor.leftUnitor _).symm

def thenG (β : S.Bridge k l) : S.Bridge j l where
  G := α.G ⋙ β.G
  carries := α.carries.comp β.carries
  e := α.e ≪≫ Functor.isoWhiskerLeft _ β.e

def iso (X : (S.src j).C) : (S.F j).obj X ≅ (S.F k).obj (α.G.obj X) := α.e.app X

def up (f : (S.F j).obj X ⟶ (S.F j).obj Y) :
    (S.F k).obj (α.G.obj X) ⟶ (S.F k).obj (α.G.obj Y) :=
  (α.iso X).inv ≫ f ≫ (α.iso Y).hom

variable (f f' : (S.F j).obj X ⟶ (S.F j).obj Y)

theorem copy_up : Copy f (α.up f) := Copy.iso f _ _

theorem up_map (g : X ⟶ Y) : α.up ((S.F j).map g) = (S.F k).map (α.G.map g) := by
  change α.e.inv.app X ≫ _ ≫ α.e.hom.app Y = (α.G ⋙ S.F k).map g
  rw [α.e.hom.naturality, Iso.inv_hom_id_app_assoc]

theorem up_comp (g : (S.F j).obj Y ⟶ (S.F j).obj Z) : α.up (f ≫ g) = α.up f ≫ α.up g := by
  simp [up]

theorem up_sub : α.up (f - f') = α.up f - α.up f' := by
  unfold up; rw [sub_comp, comp_sub]

theorem up_then (β : S.Bridge k l) :
    (α.thenG β).up f = β.up (α.up f) := by
  change ((α.iso X ≪≫ β.iso _).inv ≫ f ≫ (α.iso Y ≪≫ β.iso _).hom) = _
  simp [up]

end Bridge

/-- `f` comes (up to iso) from a stage, with the indicated poles. -/
def Born (S : Family A J) {U V : A.C} (f : U ⟶ V) (a : ℕ) (i : ℤ) (b : ℕ) (n : ℤ) : Prop :=
  ∃ (j : J) (X Y : (S.src j).C), (S.src j).Pole X a i ∧ (S.src j).Pole Y b n ∧
    ∃ g : X ⟶ Y, Copy ((S.F j).map g) f

variable {S : Family A J} {a b : ℕ} {i n : ℤ} {j k : J}
  {U V U' V' : A.C} {f : U ⟶ V} {f' : U' ⟶ V'} {X Y Z : (S.src j).C}

theorem Born.copy (d : S.Born f a i b n) (c : Copy f f') : S.Born f' a i b n := by
  obtain ⟨j, X, Y, x, y, g, b⟩ := d
  exact ⟨j, X, Y, x, y, g, b.trans c⟩

/-- Directedness, one-range on the stages, and spreading for the primary K groups. -/
structure Complete (S : Family A J) : Prop where
  ne : Nonempty J
  directed (j k : J) : ∃ l, Nonempty (S.Bridge j l) ∧ Nonempty (S.Bridge k l)
  basic : A.Basic
  stage (j : J) : (S.src j).Basic
  stage_range (j : J) : OneRange (S.src j).T
  carries (j : J) : Carries _ _ (S.F j)
  shift (j : J) (n : ℤ) : Nonempty (shiftFunctor _ n ⋙ S.F j ≅ S.F j ⋙ shiftFunctor _ n)
  twist (j : J) : Nonempty ((S.src j).tw ⋙ S.F j ≅ S.F j ⋙ A.tw)
  bornK (i : ℤ) (b : ℕ) : ∃ U V, A.Pole U 0 i ∧ A.Pole V b (2*b) ∧
    ∀ f : U ⟶ V, S.Born f 0 i b (2*b)

/-! ## Lifting between poles -/

namespace Complete

variable (h : S.Complete)
include h

theorem born_shift (d : S.Born f a i b n) (s : ℤ) :
    S.Born ((shiftFunctor A.C s).map f) a (i+s) b (n+s) := by
  obtain ⟨j, X, Y, x, y, g, c⟩ := d
  exact ⟨j, _, _, x.shift s rfl, y.shift s rfl, (shiftFunctor _ s).map g,
    (Copy.nat (h.shift j s).some g).trans (c.map _)⟩

theorem born_tw (d : S.Born f a i b n) : S.Born (A.tw.map f) (a+1) i (b+1) n := by
  obtain ⟨j, X, Y, x, y, g, c⟩ := d
  exact ⟨j, _, _, (h.stage j).tw x, (h.stage j).tw y, (S.src j).tw.map g,
    (Copy.nat (h.twist j).some g).trans (c.map _)⟩

/-- Lift pure maps. Cancel down to source weight zero (or vanishing), then
shift into K convention. -/
theorem born (u : A.Pole U a i) (v : A.Pole V b n)
    (f : U ⟶ V) : S.Born f a i b n := by
  induction a generalizing b U V with
  | zero =>
    let s := n - 2*b
    obtain ⟨_, _, x, y, d⟩ := h.bornK (i-s) b
    have e := sub_add_cancel i s
    have p : 2*(b:ℤ) + s = n := by dsimp [s]; omega
    obtain ⟨g, c⟩ := Copy.exists_left f ((x.shift s e).to u) ((y.shift s p).to v)
    obtain ⟨w, rfl⟩ := (shiftFunctor A.C s).map_surjective g
    have k := (h.born_shift (d w) s).copy c
    rwa [e, p] at k
  | succ a ih =>
    cases b with
    | zero =>
      obtain ⟨j⟩ := h.ne
      have x := (S.src j).pole (a+1) i
      have y := (S.src j).pole 0 n
      refine ⟨j, _, _, x, y, 0, ((h.carries j).pole x).to u, ((h.carries j).pole y).to v, ?_⟩
      rw [Functor.map_zero, h.basic.vanish u v (Nat.zero_lt_succ _) f, zero_comp, comp_zero]
    | succ b =>
      have x := A.pole a i
      have y := A.pole b n
      obtain ⟨g, c⟩ := Copy.exists_left f ((h.basic.tw x).to u) ((h.basic.tw y).to v)
      obtain ⟨w, rfl⟩ := (h.basic.ff x y).2 g
      exact (h.born_tw (ih x y w)).copy c

theorem range : OneRange A.T where
  simple a b f := by
    obtain ⟨j, X, Y, x, y, g, c⟩ := h.born (A.line a) (A.line b) f
    obtain ⟨w, d⟩ := Copy.exists_left g (((S.src j).line a).to x) (((S.src j).line b).to y)
    rcases (h.stage_range j).simple _ _ w with z | e
    · exact .inl (c.zero (by rw [d.zero z, Functor.map_zero]))
    · have := d.isIso e
      exact .inr (c.isIso inferInstance)
  vanish a b n e p f := by
    obtain ⟨j, X, Y, x, y, g, c⟩ := h.born (A.line a) (A.pole b n) f
    have z : Vanish X Y :=
      dim_zero.mp ((dim_iso (x.to ((S.src j).line a)) y.some).trans
        (dim_zero.mpr ((h.stage_range j).vanish a b n e p)))
    exact c.zero (by rw [z g, Functor.map_zero])

end Complete

/-! ## Lifting extensions -/

/-- Given a map at infinity, can it be made to come from a stage by
going up? -/
def Rises (S : Family A J) {j : J} {X Y : (S.src j).C}
    (v : (S.F j).obj X ⟶ (S.F j).obj Y) : Prop :=
  ∃ (k : J) (α : S.Bridge j k) (g : α.G.obj X ⟶ α.G.obj Y),
    (S.F k).map g = α.up v

namespace Rises

variable {v : (S.F j).obj X ⟶ (S.F j).obj Y}

theorem of_up (α : S.Bridge j k) (r : S.Rises (α.up v)) : S.Rises v := by
  obtain ⟨l, β, g, t⟩ := r
  exact ⟨l, α.thenG β, g, t.trans (α.up_then _ _).symm⟩

theorem pre (r : S.Rises v) (g : Z ⟶ X) : S.Rises ((S.F j).map g ≫ v) := by
  obtain ⟨k, α, w, t⟩ := r
  exact ⟨k, α, α.G.map g ≫ w, by rw [Functor.map_comp, t, α.up_comp, α.up_map]⟩

theorem of_sub (g : X ⟶ Y) (r : S.Rises (v - (S.F j).map g)) : S.Rises v := by
  obtain ⟨k, α, w, t⟩ := r
  exact ⟨k, α, w + α.G.map g, by rw [Functor.map_add, t, α.up_sub, α.up_map, sub_add_cancel]⟩

end Rises

namespace Complete

variable (h : S.Complete)
include h

/-- Lift maps between poles.

By directedness, go to a common stage with a model of this map.
Correct scalar discrepancies in the comparison isomorphisms.
-/
theorem rises_pole (x : (S.src j).Pole X a i) (y : (S.src j).Pole Y b n)
    (v : (S.F j).obj X ⟶ (S.F j).obj Y) : S.Rises v := by
  obtain ⟨k, _, _, x', y', g, c⟩ := h.born ((h.carries j).pole x) ((h.carries j).pole y) v
  obtain ⟨l, ⟨α⟩, ⟨β⟩⟩ := h.directed j k
  have u := α.carries.pole x
  have w := α.carries.pole y
  obtain ⟨g', d⟩ := Copy.exists_left (β.G.map g)
    (u.to (β.carries.pole x')) (w.to (β.carries.pole y'))
  have e : Copy ((S.F l).map g') (α.up v) :=
    (d.map _).trans ((Copy.nat β.e g).symm.trans (c.trans (α.copy_up v)))
  obtain ⟨q, t⟩ := e.scalar
    (h.basic.dim_end ((h.carries l).pole u))
    (h.basic.dim_end ((h.carries l).pole w))
  exact ⟨l, α, q • g', (map_smul (S.F l).mapAddHom.toRatLinearMap q g').trans t.symm⟩

/-- Extend a map on the sub, as the obstruction from the pole quotient
vanishes in degree 2. -/
theorem extend {P : (S.src j).C} {s : Z ⟶ X} {q : X ⟶ P}
    (t : TPair s q) (p : (S.src j).Pole P a 0) (y : (S.src j).Pole Y b 1)
    (g : Z ⟶ Y) : ∃ f, g = s ≫ f := by
  have z : Vanish (P⟦(-1:ℤ)⟧) Y :=
    dim_zero.mp ((dim_iso (p.shift (-1) rfl).some y.some).trans
      (dim_zero.mpr ((h.stage_range j).off a b (by decide) (by decide))))
  obtain ⟨_, d⟩ := t.left
  exact d.desc (z _)

/-- Lift degree-one maps to a pole. Induct by peeling off a top quotient
pole. Go up to lift the restriction; extend; now the error factors
through the quotient, so lifts after going up once more. -/
theorem rises_ext (x : (S.src j).heart X) (y : (S.src j).Pole Y b 1)
    (v : (S.F j).obj X ⟶ (S.F j).obj Y) : S.Rises v := by
  induction x using Filt.topInduction with
  | zero z =>
    let α := Bridge.refl S j
    exact ⟨j, α, 0, ((h.carries j).pairs.map_isZero (α.carries.pairs.map_isZero z)).eq_of_src _ _⟩
  | step a _ t _ ih =>
    obtain ⟨s, q, t⟩ := t
    obtain ⟨k, α, g, r⟩ := ih ((S.F j).map s ≫ v)
    apply Rises.of_up α
    have t' := α.carries.pairs t
    have p := α.carries.pole ((S.src j).line a)
    have y' := α.carries.pole y
    obtain ⟨f, rfl⟩ := h.extend t' p y' g
    rw [Functor.map_comp, α.up_comp, α.up_map] at r
    apply Rises.of_sub f
    obtain ⟨w, e⟩ := ((h.carries k).pairs t').desc (u := α.up v - (S.F k).map f)
      (by rw [comp_sub, r, sub_self])
    rw [e]
    exact (h.rises_pole p y' w).pre _

/-- Mixed objects descend. -/
theorem model (u : A.heart U) :
    ∃ (j : J) (X : (S.src j).C), (S.src j).heart X ∧ Nonempty ((S.F j).obj X ≅ U) := by
  induction u using Filt.botInduction with
  | zero z =>
    obtain ⟨j⟩ := h.ne
    have x := isZero_zero (S.src j).C
    exact ⟨j, _, .zero x, ⟨((h.carries j).pairs.map_isZero x).iso z⟩⟩
  | step a _ t _ ih =>
    obtain ⟨j, X, x, ⟨e⟩⟩ := ih
    have y := (S.src j).pole a 1
    obtain ⟨_, d, u⟩ := t.right.transport (Iso.refl _) e.symm
      ((A.pole a 1).to ((h.carries j).pole y))
    obtain ⟨k, α, g, r⟩ := h.rises_ext x y d
    obtain ⟨Z, _, z⟩ := tfiber g
    refine ⟨k, Z, .ext z.vert.left
      ((α.carries.pole y).shift (-1) rfl).heart (α.carries.heart x), ?_⟩
    exact ((h.carries k).pairs z).fiber_iso u (α.iso X).symm (α.iso _).symm
      (by rw [r]; simp [Bridge.up])

theorem joint (u : A.heart U) (v : A.heart V) :
    ∃ (j : J) (X Y : (S.src j).C), (S.src j).heart X ∧ (S.src j).heart Y ∧
      Nonempty ((S.F j).obj X ≅ U) ∧ Nonempty ((S.F j).obj Y ≅ V) := by
  obtain ⟨j, X, x, ⟨e⟩⟩ := h.model u
  obtain ⟨k, Y, y, ⟨d⟩⟩ := h.model v
  obtain ⟨l, ⟨α⟩, ⟨β⟩⟩ := h.directed j k
  exact ⟨l, _, _, α.carries.heart x, β.carries.heart y,
    ⟨(α.iso X).symm ≪≫ e⟩, ⟨(β.iso Y).symm ≪≫ d⟩⟩

end Complete
end Family
end Scene
end OAI.NumberTheory.Transcendence.MixedTate.MT
