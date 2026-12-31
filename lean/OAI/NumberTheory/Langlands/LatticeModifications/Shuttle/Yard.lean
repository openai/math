module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Linear.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Inlet

/-!
# The raw linear category
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory Supply PIT Filter
open scoped Ac

/-- Grains satisfying `p`, with germs of supported active entries
(through the viewer), ordered by actual year widths. -/
@[ext] structure Yard {I : Type} {M : Machine I} (_U : UFrame I) (_v : Viewer M)
    (_r : Region M) (p : Grain M.N → Prop) where
  grain : Grain M.N
  grown : p grain

namespace Yard

variable {I : Type} {M : Machine I} {U : UFrame I} {v : Viewer M}
    {r : Region M} {p : Grain M.N → Prop}
    {a b c : Yard U v r p}

section
local instance : CategoryStruct (Yard U v r p) where
  Hom a b := Inlet U v r a.grain b.grain
  id a := Inlet.id _ _ _ a.grain
  comp := Inlet.seq

def year (f : a ⟶ b) : ∀ i, Stream v a.grain b.grain i :=
  Inlet.atY f

lemma safe (f : a ⟶ b) :
    ∀ᶠ i in U.f, Safe v r a.grain b.grain i (year f i) :=
  Inlet.safe f

lemma year_ext {f g : a ⟶ b} (h : ∀ᶠ i in U.f, year f i = year g i) :
    f = g := Inlet.ext h

lemma year_id (a : Yard U v r p) :
    ∀ᶠ i in U.f, year (𝟙 a) i = Ent.id .. :=
  Inlet.atY_id ..

lemma year_comp (f : a ⟶ b) (g : b ⟶ c) :
    ∀ᶠ i in U.f, year (f ≫ g) i = (year f i).seq (year g i) :=
  Inlet.atY_seq ..

instance : Category (Yard U v r p) where
  id_comp {a b} f := year_ext (by
    filter_upwards [year_comp (𝟙 a) f, year_id a] with i e e'
    rw [e, e', Ent.id_seq])
  comp_id {a b} f := year_ext (by
    filter_upwards [year_comp f (𝟙 b), year_id b] with i e e'
    rw [e, e', Ent.seq_id])
  assoc f g h := year_ext (by
    filter_upwards [year_comp (f ≫ g) h, year_comp f g, year_comp f (g ≫ h),
      year_comp g h] with i e e' k k'
    rw [e, e', k, k', Ent.seq_assoc])

end

section
local instance : AddCommGroup (a ⟶ b) :=
  inferInstanceAs (AddCommGroup (Inlet ..))

lemma year_add (f g : a ⟶ b) :
    ∀ᶠ i in U.f, year (f+g) i = year f i + year g i :=
  Jet.atY_add ..

instance : Preadditive (Yard U v r p) where
  add_comp _ _ _ f f' g := year_ext (by
    filter_upwards [year_comp (f+f') g, year_add (f ≫ g) (f' ≫ g), year_comp f g,
      year_comp f' g, year_add f f'] with i e e' k k' s
    rw [e, e', k, k', s, Ent.add_seq])
  comp_add _ _ _ f g g' := year_ext (by
    filter_upwards [year_comp f (g+g'), year_add (f ≫ g) (f ≫ g'), year_comp f g,
      year_comp f g', year_add g g'] with i e e' k k' s
    rw [e, e', k, k', s, Ent.seq_add])
end

@[instance_reducible] def ofModule (C : Type) [Category.{0} C] [Preadditive C]
    [m : ∀ a b : C, Module ℚ (a ⟶ b)] : Linear ℚ C where
  homModule := m
  smul_comp a _ _ q f g := map_rat_smul (Preadditive.rightComp a g) q f
  comp_smul _ _ c f q g := map_rat_smul (Preadditive.leftComp c f) q g

instance : Linear ℚ (Yard U v r p) :=
  @ofModule _ _ _ (fun _ _ => inferInstanceAs (Module ℚ (Inlet ..)))

lemma year_zero (a b : Yard U v r p) :
    ∀ᶠ i in U.f, year (0 : a ⟶ b) i = 0 :=
  Jet.atY_zero

lemma year_smul (q : ℚ) (f : a ⟶ b) :
    ∀ᶠ i in U.f, year (q • f) i = q • year f i :=
  Jet.atY_smul ..

def hom (a b : Yard U v r p) (f : ∀ i, Stream v a.grain b.grain i)
    (h : ∀ᶠ i in U.f, Safe v r a.grain b.grain i (f i)) : a ⟶ b :=
  Inlet.mk f h

lemma year_hom (a b : Yard U v r p) (f : ∀ i, Stream v a.grain b.grain i)
    (h : ∀ᶠ i in U.f, Safe v r a.grain b.grain i (f i)) :
    ∀ᶠ i in U.f, year (hom a b f h) i = f i :=
  Inlet.atY_mk f h

section
variable {s : Region M} {q : Grain M.N → Prop} (h : ∀ᶠ i in U.f, r i ≤ s i)
    (k : p ≤ q)

def widen : Yard U v r p ⥤ Yard U v s q where
  obj a := ⟨a.grain, k _ a.grown⟩
  map := Inlet.up h
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (widen (v := v) h k).Additive where
  map_add := by intros; rfl

instance : (widen (v := v) h k).Faithful where
  map_injective h' := year_ext (.of_forall fun i => by
    have hh := congrArg (fun f => year f i) h'
    exact hh)

def lift (U : UFrame I) (v : Viewer M) (r : Region M)
    (k : p ≤ q) : Yard U v r p ⥤ Yard U v r q :=
  widen (.of_forall fun _ => le_rfl) k

instance : (lift U v r k).Additive := by unfold lift; infer_instance
instance : (lift U v r k).Faithful := by unfold lift; infer_instance
instance : (lift U v r k).Full where
  map_surjective f := ⟨f, rfl⟩

end

def Forward (a b : Yard U v r p) : Prop :=
  ∀ᶠ i in U.f, a.grain.year i ≤ b.grain.year i

lemma Forward.refl (a : Yard U v r p) : a.Forward a :=
  .of_forall fun _ => le_rfl

lemma Forward.trans (h : a.Forward b) (k : b.Forward c) : a.Forward c :=
  ((show ∀ᶠ _ in U.f, _ from h).and k).mono fun _ s => le_trans s.1 s.2

lemma forward {f : a ⟶ b} (h : f ≠ 0) : a.Forward b := by
  unfold Forward
  by_contra e
  refine h (year_ext ?_)
  rw [← Ultrafilter.eventually_not] at e
  filter_upwards [safe f, e, year_zero a b] with i hs hn hz
  rw [hz]
  exact hs.thin hn

end Yard

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
