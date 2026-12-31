module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart.Model

/-!
# Spread

Auxiliary construction for the record theorem. A spread is a functor on
the chart presentation, with many copies per test. We need ext and descent
for such objects.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart
open CategoryTheory Sites

variable {k : Type} [CommRing k] {κ : Cardinal.{0}} {X : Chart κ (Aff k)}
  {I : X.model.Test → Type*} {D : Type*} [Category D]

/-- Functor out of the chart presentation; each test has a family of objects. -/
structure Spread (Y : ∀ a, I a → D) where
  map {a b} (A : I a) (B : I b) (f : a ⟶ b) : Y a A ⟶ Y b B
  id {a} (A : I a) : map A A (𝟙 a) = 𝟙 _
  comp {a b c} (A : I a) (B : I b) (C : I c) (f : a ⟶ b) (g : b ⟶ c) :
    map A B f ≫ map B C g = map A C (f ≫ g)

namespace Spread

variable {Y : ∀ a, I a → D}

instance {a b} (F : Spread Y) (A : I a) (B : I b) (f : a ⟶ b) [IsIso f] :
    IsIso (F.map A B f) :=
  ⟨F.map B A (inv f),
    by rw [comp, IsIso.hom_inv_id, id],
    by rw [comp, IsIso.inv_hom_id, id]⟩

/-- To compare spreads, it suffices to compare on generators, with a
connected comparison for identities. -/
theorem compare (F G : Spread Y)
    (inh : ∀ a, Nonempty (I a))
    (conn : ∀ (a) (P : I a → Prop),
      (∀ A B, F.map A B (𝟙 a) = G.map A B (𝟙 a) → (P A ↔ P B)) →
      ∀ A, P A → ∀ B, P B)
    (base : ∀ a b p m h (B : I b), ∃ A : I a,
      F.map A B (gen p m h) = G.map A B (gen p m h)) :
    ∀ a b (A : I a) (B : I b) f, F.map A B f = G.map A B f := by
  have step (a b p m h) (A : I a) (B : I b) :
      F.map A B (gen p m h) = G.map A B (gen p m h) := by
    obtain ⟨A₀, h₀⟩ := base a b p m h B
    refine conn a (fun i => F.map i B (gen p m h) = G.map i B (gen p m h)) ?_ A₀ h₀ A
    intro i j e
    calc
      _ ↔ (F.map i j (𝟙 a) ≫ F.map j B (gen p m h) =
          G.map i j (𝟙 a) ≫ G.map j B (gen p m h)) := by rw [comp, comp, Category.id_comp]
      _ ↔ _ := by rw [e, cancel_epi]
  intro _ _ A B f
  refine hom_induction (fun a b f => ∀ A B, F.map A B f = G.map A B f)
    step ?_ ?_ _ _ f A B
  · intro S a b m h B A
    have e : F.map A B (vgen m h) = G.map A B (vgen m h) := step ..
    apply (cancel_epi (F.map A B (vgen m h))).mp
    rw [comp, e, comp, IsIso.hom_inv_id, id, id]
  · intro a b c f g hf hg A C
    obtain ⟨B⟩ := inh b
    rw [← F.comp A B, ← G.comp A B, hf, hg]

end Spread

/-- Generator-level presentation for spread. -/
structure RawSpread (Y : ∀ a, I a → D) where
  map {a b} (A : I a) (B : I b) (f : rawOf a ⟶ rawOf b) : Y a A ⟶ Y b B
  id {a} (A : I a) : map A A (𝟙 _) = 𝟙 _
  comp {a b c} (A : I a) (B : I b) (C : I c)
    (f : rawOf a ⟶ rawOf b) (g : rawOf b ⟶ rawOf c) :
    map A B f ≫ map B C g = map A C (f ≫ g)
  vert {a b} (A : I a) (B : I b) (f : rawOf a ⟶ rawOf b) :
    X.Vertical f → IsIso (map A B f)

namespace RawSpread

variable {Y : ∀ a, I a → D}

/-- Extend to the chart presentation. -/
theorem extend (F : RawSpread Y) (inh : ∀ a, Nonempty (I a)) :
    ∃ G : Spread Y, ∀ (a b) (A : I a) (B : I b) p m h,
      G.map A B (gen p m h) = F.map A B (rawGen a b p m h) := by
  let d a := (inh a).some
  let v : X.raw.Test → X.model.Test := fun x => ⟨_, x.data⟩
  let f : X.raw.Test ⥤ D := {
    obj x := Y (v x) (d _)
    map {x y} := F.map (d (v x)) (d (v y))
    map_id x := F.id (d _)
    map_comp {x y z} _ _ := (F.comp (d (v x)) (d (v y)) (d (v z)) ..).symm
  }
  have can : CanDescend f := fun {x y} => F.vert (d (v x)) (d (v y))
  let L {a b : X.model.Test} (g : a ⟶ b) : Y a (d a) ⟶ Y b (d b) := (descend f can).map g
  have lc {a b c : X.model.Test} (g : a ⟶ b) (h : b ⟶ c) :
      L (g ≫ h) = L g ≫ L h := (descend f can).map_comp g h
  have cancel {a} (A B : I a) :
      F.map A B (𝟙 _) ≫ F.map B A (𝟙 _) = 𝟙 _ := by rw [F.comp, Category.id_comp, F.id]
  let G : Spread Y := {
    map {a b} A B g := F.map A (d a) (𝟙 _) ≫ L g ≫ F.map (d b) B (𝟙 _)
    id {a} A := by
      have e : L (𝟙 a) = 𝟙 _ := (descend f can).map_id a
      rw [e, Category.id_comp, cancel]
    comp {a b c} A B C g h := by
      rw [Category.assoc, Category.assoc]
      rw [← Category.assoc (F.map (d b) B _), cancel, Category.id_comp,
          lc, Category.assoc]
  }
  refine ⟨G, fun a b A B p m h => ?_⟩
  change F.map _ _ _ ≫ L (gen p m h) ≫ F.map _ _ _ = _
  have e : L (gen (a := a) (b := b) p m h) = F.map (d a) (d b) (rawGen a b p m h) :=
    descend_gen f can ..
  rw [e, F.comp, F.comp, Category.comp_id, Category.id_comp]

end RawSpread
end OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart
