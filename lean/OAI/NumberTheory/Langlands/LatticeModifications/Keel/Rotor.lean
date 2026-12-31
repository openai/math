module

public import Mathlib.CategoryTheory.Iso

/-!
# Steady summand common to two consecutive arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Keel

open CategoryTheory

variable {C D : Type*} [Category* C] [Category* D]
variable {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- Splitting data for the sustained part of a two-step system.
Includes factorization through the past and through the future; hence the
idempotent is absolute — functors take it to the corresponding idempotent
irrespective of exactness. -/
structure Rotor where
  tip : C
  i : tip ⟶ Y
  p : Y ⟶ tip
  retract : i ≫ p = 𝟙 _
  fixes : f ≫ p ≫ i = f
  fixed : p ≫ i ≫ g = g
  enters : ∃ t, t ≫ f = i
  leaves : ∃ t, g ≫ t = p

namespace Rotor

attribute [reassoc (attr := simp)] Rotor.retract
attribute [reassoc] Rotor.fixed Rotor.fixes

variable {f g}

def map (r : Rotor f g) (F : C ⥤ D) : Rotor (F.map f) (F.map g) where
  tip := F.obj r.tip
  i := F.map r.i
  p := F.map r.p
  retract := by simp [← F.map_comp]
  fixes := by rw [← F.map_comp, ← F.map_comp, r.fixes]
  fixed := by rw [← F.map_comp, ← F.map_comp, r.fixed]
  enters := by
    obtain ⟨t,e⟩ := r.enters
    exact ⟨F.map t, by rw [← F.map_comp, e]⟩
  leaves := by
    obtain ⟨t,e⟩ := r.leaves
    exact ⟨F.map t, by rw [← F.map_comp, e]⟩

variable (r : Rotor f g)
variable {X' Y' Z' : C} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} (r' : Rotor f' g')

@[reassoc]
theorem i_sq {u : X ⟶ X'} {v : Y ⟶ Y'} (hf : f ≫ v = u ≫ f') :
    r.i ≫ v ≫ r'.p ≫ r'.i = r.i ≫ v := by
  obtain ⟨t,e⟩ := r.enters
  rw [← e, Category.assoc, ← Category.assoc f, hf, Category.assoc, r'.fixes,
    Category.assoc, hf]

@[reassoc]
theorem p_sq {v : Y ⟶ Y'} {w : Z ⟶ Z'} (hg : g ≫ w = v ≫ g') :
    r.p ≫ r.i ≫ v ≫ r'.p = v ≫ r'.p := by
  obtain ⟨t,e⟩ := r'.leaves
  rw [← e, ← Category.assoc v, ← hg, Category.assoc, r.fixed_assoc]

/-- Two splittings give canonically isomorphic objects. -/
def uniqueIso (r' : Rotor f g) : r.tip ≅ r'.tip where
  hom := r.i ≫ r'.p
  inv := r'.i ≫ r.p
  hom_inv_id := by
    simpa using r.i_sq_assoc r' (v := 𝟙 _) (u := 𝟙 _) (by simp) r.p
  inv_hom_id := by
    simpa using r'.i_sq_assoc r (v := 𝟙 _) (u := 𝟙 _) (by simp) r'.p

end Rotor

/-- A von Neumann regularity condition for a *pair* of consecutive arrows. -/
def Splice : Prop :=
  ∃ t, f ≫ g ≫ t ≫ f = f ∧ g ≫ t ≫ f ≫ g = g

/-- A factorization of an arrow, with local cancellation.
All the cancellation required is inside suitable hearts. -/
structure Knot where
  mid : C
  q : X ⟶ mid
  j : mid ⟶ Y
  fac : q ≫ j = f

attribute [reassoc] Knot.fac

namespace Knot

variable {f g}

/-- Double cancellation against the identity. -/
def Cancels (K : Knot f) : Prop :=
  ∀ {e : K.mid ⟶ K.mid}, K.q ≫ e ≫ K.j = f → e = 𝟙 _

theorem isIso_link (k : Knot f) (l : Knot g) (hk : k.Cancels) (hl : l.Cancels)
    (r : Splice f g) : IsIso (k.j ≫ l.q) := by
  obtain ⟨t,x,y⟩ := r
  refine ⟨l.j ≫ t ≫ k.q, hk ?_, hl ?_⟩
  · simpa only [Category.assoc, Knot.fac, Knot.fac_assoc]
  · simpa only [Category.assoc, Knot.fac, Knot.fac_assoc]

variable {W V : C} {a : W ⟶ X} {d : Z ⟶ V}

/-- Four arrow system with links invertible: the steady splitting at the middle. -/
def rotor (e : Knot a) (k : Knot f) (l : Knot g) (n : Knot d)
    [IsIso (e.j ≫ k.q)] [IsIso (k.j ≫ l.q)] [IsIso (l.j ≫ n.q)] : Rotor f g where
  tip := k.mid
  i := k.j
  p := l.q ≫ inv (k.j ≫ l.q)
  retract := by rw [← Category.assoc, IsIso.hom_inv_id]
  fixes := by
    conv_lhs => lhs; rw [← k.fac]
    rw [Category.assoc, Category.assoc, ← Category.assoc k.j, IsIso.hom_inv_id_assoc, k.fac]
  fixed := by
    conv_lhs => rhs; rhs; rw [← l.fac]
    rw [Category.assoc, ← Category.assoc k.j, IsIso.inv_hom_id_assoc, l.fac]
  enters := by
    refine ⟨inv (e.j ≫ k.q) ≫ e.j, ?_⟩
    conv_lhs => rhs; rw [← k.fac]
    rw [Category.assoc, ← Category.assoc e.j, IsIso.inv_hom_id_assoc]
  leaves := by
    refine ⟨n.q ≫ inv (l.j ≫ n.q) ≫ inv (k.j ≫ l.q), ?_⟩
    conv_lhs => lhs; rw [← l.fac]
    rw [Category.assoc, ← Category.assoc l.j, IsIso.hom_inv_id_assoc]

end Knot

end OAI.NumberTheory.Langlands.LatticeModifications.Keel
