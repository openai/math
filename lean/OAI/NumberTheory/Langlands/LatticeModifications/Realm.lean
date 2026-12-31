module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emblem

/-! Unary crown gives a Province. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

variable {l : S.Scope p} {g : Rise l Unit} {D : Diadem g} (k : Crown D)

variable {y : ℕ → S.QuakeShape}

abbrev Rise.solo (g : Rise l Unit) (z : g.Tags) : l.Quake := g.quake z ()

/-- Recover a pair in the unary shape, along equality of shape. -/
def Rise.only (g : Rise l Unit) (q : l.Quake) (h : q.shape = g.y ())
    (x : q.Pair) : g.Sites (fun _ => q.tag) :=
  fun _ =>
    have e : g.solo (fun _ => q.tag) = q := by
      cases q with
      | mk b tag => change b = _ at h; subst b; rfl
    e.symm ▸ x

theorem Rise.only_solo (z : g.Tags) (x : (g.solo z).Pair) :
    g.only (g.solo z) rfl x = fun _ => x :=
  rfl

def Rise.Guard.one (g : Rise l Unit) (y : ℕ → S.QuakeShape) (j) (h : g.y () = y j) :
    g.Guard y {j} where
  index :=
    { toFun := fun _ => ⟨j, Finset.mem_singleton_self _⟩
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun i => Subtype.ext (Finset.mem_singleton.mp i.property).symm }
  eq _ := h

namespace Crown

open Classical in
/-- Unary province. Inside on matching shape and fitted tags. -/
abbrev province : Province l where
  O := k.O g.one
  inside q := q.shape = g.y () ∧ D.Fits (fun _ => q.tag)
  site q x :=
    if h : q.shape = g.y () then k.loc _ (g.only q h x) else k.anchor
  anchor := k.anchor

variable {z : g.Tags}

theorem inside (hz : D.Fits z) : k.province.inside (g.solo z) :=
  ⟨rfl,hz⟩

theorem province_site_of (q : l.Quake) (h : q.shape = g.y ()) (x : q.Pair) :
    k.province.site q x = k.loc _ (g.only q h x) :=
  dite_eq_left h

theorem province_site (x : (g.solo z).Pair) :
    k.province.site _ x = k.loc z (fun _ => x) :=
  k.province_site_of _ rfl x

theorem province_loc (j) (h : g.y () = y j)
    {v : Venue l y} {Z} (hj : ({j} : Finset ℕ) ⊆ Z) (a : v.Pose Z) :
    k.province.loc j a = k.loc _ ((Rise.Guard.one g y j h).sites hj a) := by
  rw [Province.loc_mem _ _ (hj (Finset.mem_singleton_self j)), province_site_of _ _ h.symm]
  obtain ⟨b,n⟩ := g
  have he : b = fun _ => y j := funext fun _ => h
  subst b
  rfl

theorem province_legitimate (j) (h : g.y () = y j) :
    k.Legitimate (Rise.Guard.one g y j h) g.one (k.province.legend y j) := by
  refine ⟨⟨k.province.loc j, k.province_loc j h⟩, ?_⟩
  rfl

variable {k}

theorem province_ok {c : Census} (a : c.accept k)
    (j) (v : Venue l y) (h : k.province.inside (v.quake j)) :
    (c.emblem l).ok (k.province.legend y j) v :=
  (k.province_legitimate j h.1.symm).ok a h.2

theorem province_open {c : Census} (a : c.accept k) (b : k.province.Honest)
    (j) (v : Venue l y) (h : k.province.inside (v.quake j)) :
    (c.emblem l).OpenAt (k.province.legend y j) v :=
  ⟨inferInstance, b.legend h rfl, province_ok a _ _ h⟩

end Crown

end OAI.NumberTheory.Langlands.LatticeModifications
