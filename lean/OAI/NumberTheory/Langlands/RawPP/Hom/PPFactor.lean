module

public import OAI.NumberTheory.Langlands.RawPP.Hom.PPImage

/-!
# Factoring predicate-system homomorphisms

Through a surjection (descend), inverting bijections, through an injection
(liftThrough). No realizability needed.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP.Hom

variable {C : Ac} {S T U : RawPP C} {X : C}

def Injective (f : S.Hom T) : Prop :=
  ∀ ⦃X⦄, Function.Injective (f.app (X := X))

def Surjective (f : S.Hom T) : Prop :=
  ∀ ⦃X⦄, Function.Surjective (f.app (X := X))

theorem Injective.comp {g : T.Hom U} {f : S.Hom T} (hg : g.Injective) (hf : f.Injective) :
    (g.comp f).Injective :=
  fun _ _ _ e => hf (hg e)

theorem Surjective.comp {g : T.Hom U} {f : S.Hom T} (hg : g.Surjective) (hf : f.Surjective) :
    (g.comp f).Surjective := by
  intro X r
  obtain ⟨q, rfl⟩ := hg r
  obtain ⟨p, rfl⟩ := hf q
  exact ⟨p, rfl⟩

theorem surjective_iff {f : S.Hom T} : f.Surjective ↔ f.range = ⊤ :=
  ⟨fun h => top_unique fun _ q _ => h q, fun e _ q => by change f.range.mem q; simp [e]⟩

theorem Injective.le_iff {f : S.Hom T} (hf : f.Injective) {p q : S.pred X} :
    f p ≤ f q ↔ p ≤ q :=
  ⟨fun h => inf_eq_left.mp (hf (by rw [f.app_inf, inf_of_le_left h])), fun h => f.mono h⟩

section Descend

variable (f : S.Hom U) (g : S.Hom T)
  (hg : g.Surjective)
  (h : ∀ ⦃X⦄ ⦃p q : S.pred X⦄, g p = g q → f p = f q)

include hg h in
theorem exists_descend : ∃ k : T.Hom U, ∀ ⦃X⦄ (p : S.pred X), k (g p) = f p := by
  let k {X} (q : T.pred X) := f (hg q).choose
  have hk {X} (p : S.pred X) : k (g p) = f p := h (hg (g p)).choose_spec
  exact ⟨{
    app := k
    app_top := by
      intro X
      rw [← g.app_top, hk, app_top]
    app_bot := by
      intro X
      rw [← g.app_bot, hk, app_bot]
    app_sup := by
      intro X p q
      obtain ⟨p, rfl⟩ := hg p
      obtain ⟨q, rfl⟩ := hg q
      rw [← g.app_sup, hk, hk, hk, app_sup]
    app_inf := by
      intro X p q
      obtain ⟨p, rfl⟩ := hg p
      obtain ⟨q, rfl⟩ := hg q
      rw [← g.app_inf, hk, hk, hk, app_inf]
    app_map := by
      intro X Y a p
      obtain ⟨p, rfl⟩ := hg p
      rw [← g.app_map, hk, hk, app_map]
    app_pre := by
      intro X Y a p
      obtain ⟨p, rfl⟩ := hg p
      rw [← g.app_pre, hk, hk, app_pre] }, @hk⟩

/-- Descend through a surjective homomorphism. -/
noncomputable def descend : T.Hom U :=
  (exists_descend f g hg h).choose

@[simp] theorem descend_app (p : S.pred X) : f.descend g hg h (g p) = f p :=
  (exists_descend f g hg h).choose_spec p

end Descend

section Inv

variable (f : S.Hom T) (hi : f.Injective) (hs : f.Surjective)

/-- Inverse of a bijective homomorphism. -/
noncomputable def inv : T.Hom S :=
  (Hom.id S).descend f hs fun _ _ _ e => hi e

@[simp] theorem inv_app (p : S.pred X) : f.inv hi hs (f p) = p :=
  descend_app ..

@[simp] theorem app_inv (q : T.pred X) : f (f.inv hi hs q) = q := by
  obtain ⟨p, rfl⟩ := hs q
  rw [inv_app]

end Inv

/-- Restrict codomain to the range. -/
def rangeRestrict (f : S.Hom T) : S.Hom f.range.raw :=
  f.range.lift f (fun p => f.app_mem_range p)

theorem surjective_rangeRestrict (f : S.Hom T) : f.rangeRestrict.Surjective := by
  intro X q
  obtain ⟨p, hp⟩ := q.property
  exact ⟨p, f.range.incl_injective hp⟩

theorem Injective.rangeRestrict {f : S.Hom T} (hf : f.Injective) :
    f.rangeRestrict.Injective :=
  fun _ _ _ e => hf (congrArg f.range.incl.app e)

section LiftThrough

variable (f : S.Hom U) (g : T.Hom U) (hg : g.Injective)
  (h : f.range ≤ g.range)

/-- Factor through an injective homomorphism. -/
noncomputable def liftThrough : S.Hom T :=
  (g.rangeRestrict.inv hg.rangeRestrict g.surjective_rangeRestrict).comp
    (g.range.lift f (fun p => h (f.app_mem_range p)))

@[simp] theorem app_liftThrough (p : S.pred X) : g (f.liftThrough g hg h p) = f p :=
  congrArg g.range.incl.app
    (g.rangeRestrict.app_inv hg.rangeRestrict g.surjective_rangeRestrict
      (g.range.lift f (fun q => h (f.app_mem_range q)) p))

end LiftThrough

end OAI.NumberTheory.Langlands.RawPP.Hom
