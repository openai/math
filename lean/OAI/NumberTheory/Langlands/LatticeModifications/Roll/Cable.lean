module

public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Roll

/-!
# Interpolating more edges of a roll

A roll has arrows in the seed direction indexed by the edges of the seed graph.
A `Cable` here is a hypothetical extra such edge, or rather what it'd do where live.
We say `Tuned` if a *single arrow* realizes it in a strong sense: under
every comparison of the seed-representation with any live slice of the roll,
it agrees.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Roll
open CategoryTheory DG Filter

variable {G H : Graph}
variable {A C T : Type} [SmallCategory A] [SmallCategory C] [SmallCategory T]

abbrev Cable (R : Roll G T A) (x y : G.Obj) :=
  ∀ t, R.live x t → R.live y t → (R.obj x t ⟶ R.obj y t)

variable {x y z w : G.Obj}

def hook (R : Roll G T A) (e : G.edge x y) : R.Cable x y :=
  fun t _ _ => R.stroke e t

structure Flash (R : Roll G T A) (r : G.Rep C) (t : T) where
  D : Type
  [cat : SmallCategory D]
  F : A ⥤ D
  V : C ⥤ D
  iso (x : G.Obj) : R.live x t → (V.obj (r.obj x) ≅ F.obj (R.obj x t))
  natural {x y : G.Obj} (e : G.edge x y) (hx hy) :
    V.map (r.map e) ≫ (iso y hy).hom = (iso x hx).hom ≫ F.map (R.stroke e t)

attribute [instance] Flash.cat

variable {R : Roll G T A} {r : G.Rep C}

namespace Flash

variable {t : T} (u : R.Flash r t)

def Has (f : r.obj x ⟶ r.obj y) (hx : R.live x t) (hy : R.live y t)
    (a : R.obj x t ⟶ R.obj y t) : Prop :=
  u.V.map f ≫ (u.iso y hy).hom = (u.iso x hx).hom ≫ u.F.map a

lemma id (hx : R.live x t) : u.Has (𝟙 _) hx hx (𝟙 _) := by simp [Has]

variable {u}

namespace Has

variable {hx : R.live x t} {hy : R.live y t} {hz : R.live z t}
variable {f f' : r.obj x ⟶ r.obj y} {a : R.obj x t ⟶ R.obj y t}

lemma eq (h : u.Has f hx hy a) (h' : u.Has f' hx hy a) : u.V.map f = u.V.map f' := by
  exact (cancel_mono (u.iso y hy).hom).mp (Eq.trans h (Eq.symm h'))

lemma comp (h : u.Has f hx hy a)
    {g : r.obj y ⟶ r.obj z} {b : R.obj y t ⟶ R.obj z t} (h' : u.Has g hy hz b) :
    u.Has (f ≫ g) hx hz (a ≫ b) := by
  unfold Has at *
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, h', ← Category.assoc,
    h, Category.assoc]

lemma iso (h : u.Has f hx hy a) [IsIso a] : IsIso (u.V.map f) := by
  unfold Has at h
  rw [← ((u.iso y hy).comp_inv_eq).mpr h.symm]; infer_instance

lemma of_right {g : r.obj y ⟶ r.obj z} [IsIso g] {b : R.obj y t ⟶ R.obj z t}
    (h : u.Has (f ≫ g) hx hz (a ≫ b)) (k : u.Has g hy hz b) : u.Has f hx hy a := by
  unfold Has at *
  rw [Functor.map_comp, Functor.map_comp] at h
  have : IsIso (u.F.map b) := by
    rw [(u.iso y hy).eq_inv_comp.mpr k.symm]
    infer_instance
  rw [← cancel_mono (u.F.map b), Category.assoc, ← k, ← Category.assoc, h, Category.assoc]

lemma of_left {g : r.obj y ⟶ r.obj z} [IsIso f] {b : R.obj y t ⟶ R.obj z t}
    (h : u.Has (f ≫ g) hx hz (a ≫ b)) (k : u.Has f hx hy a) : u.Has g hy hz b := by
  unfold Has at *
  rw [Functor.map_comp, Functor.map_comp] at h
  rw [← cancel_epi (u.V.map f), ← Category.assoc, h, ← Category.assoc, ← k,
    Category.assoc]

end Has

end Flash

def Tuned (r : G.Rep C) (a : R.Cable x y) (f : r.obj x ⟶ r.obj y) : Prop :=
  ∀ ⦃t⦄ (u : R.Flash r t) (hx hy), u.Has f hx hy (a t hx hy)

lemma tuned_hook (r : G.Rep C) (e : G.edge x y) :
    Tuned r (R.hook e) (r.map e) :=
  fun _ u => u.natural e

lemma tuned_id (R : Roll G T A) (r : G.Rep C) (x : G.Obj) :
    Tuned r (fun _ _ _ => 𝟙 _ : R.Cable x x) (𝟙 _) :=
  fun _ u h _ => u.id h

/-- Live cofinally; comparisons separate and detect isomorphisms. -/
structure Crisp (R : Roll G T A) (r : G.Rep C) (l : Filter T) : Prop where
  high (x : G.Obj) : ∀ᶠ t in l, R.live x t
  eq {x y : G.Obj} {f g : r.obj x ⟶ r.obj y} :
    (∀ᶠ t in l, ∀ u : R.Flash r t, u.V.map f = u.V.map g) → f = g
  iso {x y : G.Obj} {f : r.obj x ⟶ r.obj y} :
    (∀ᶠ t in l, ∀ u : R.Flash r t, IsIso (u.V.map f)) → IsIso f

variable {l : Filter T}

lemma Tuned.unique {a : R.Cable x y} {f g}
    (hf : Tuned r a f) (hg : Tuned r a g) (c : Crisp R r l) : f = g := by
  apply c.eq
  filter_upwards [c.high x, c.high y] with _ hx hy u
  exact (hf u hx hy).eq (hg u hx hy)

lemma Tuned.iso {a : R.Cable x y} {f}
    (hf : Tuned r a f) (c : Crisp R r l)
    (h : ∀ᶠ t in l, ∀ hx hy, IsIso (a t hx hy)) : IsIso f := by
  apply c.iso
  filter_upwards [c.high x, c.high y, h] with _ hx hy i u
  have := i hx hy
  exact (hf u hx hy).iso

section Sale

variable {x' y' : G.Obj}

/-- Realizing a cable `f` by a zigzag of edges
`x → x' ← z → y' ← y`. The equations do not require any invertibility
of the edges in the raw roll. Only the representing arrows in `r` of the two
backwards edges need be invertible. -/
lemma tuned_zigzag {i : G.edge x x'} {j : G.edge y y'}
    {a : G.edge z x'} {b : G.edge z y'}
    [IsIso (r.map j)] [IsIso (r.map a)] (f : R.Cable x y)
    (e : ∀ t (hx : R.live x t) (hy : R.live y t),
      R.live x' t ∧ R.live y' t ∧ R.live z t ∧
      ∃ g, f t hx hy ≫ R.stroke j t = R.stroke i t ≫ g ∧
        R.stroke a t ≫ g = R.stroke b t) :
    Tuned r f (r.map i ≫ inv (r.map a) ≫ r.map b ≫ inv (r.map j)) := by
  intro t u hx hy
  obtain ⟨hx',hy',hz,g,h₁,h₂⟩ := e t hx hy
  have hg : u.Has (inv (r.map a) ≫ r.map b) hx' hy' g := by
    refine Flash.Has.of_left ?_ (tuned_hook r a u hz hx')
    rw [hook, h₂, IsIso.hom_inv_id_assoc]
    exact tuned_hook r b u hz hy'
  refine Flash.Has.of_right ?_ (tuned_hook r j u hy hy')
  rw [hook, h₁, Category.assoc, Category.assoc, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]
  exact (tuned_hook r i u hx hx').comp hg

end Sale

end OAI.NumberTheory.Langlands.LatticeModifications.Roll
