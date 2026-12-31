module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Yard
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Cost

/-!
# Raw arrows of a hedge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory Supply PIT Filter
open scoped Ac

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
  {p : Grain M.N → Prop} {a b : Yard H.st.U v H.region p}

/-- All grown seeds. -/
abbrev Raw (H : Hedge M) (v : Viewer M) :=
  Yard H.st.U v H.region H.Grown

def catchYear (v : Viewer M) {x y : Grain M.N} (f : Shoot M x y) (i : I) :
    Stream v x y i :=
  Car.mk ((v.lamp i).eye.map (f.val i).arr)

lemma safeCatch (f : H.Arrow a.grain b.grain) :
    ∀ᶠ i in H.st.U.f, Safe v H.region a.grain b.grain i (catchYear v f.shoot i) := by
  filter_upwards [f.legal.width, f.legal.supports] with i hi hs
  exact ⟨(v.lamp i).eye.supports_map hs, fun h => (h hi).elim⟩

def catchEdge (a b : Yard H.st.U v H.region p) (f : H.Arrow a.grain b.grain) :
    a ⟶ b :=
  Yard.hom _ _ _ (safeCatch f)

lemma yearCatch (f : H.Arrow a.grain b.grain) :
    ∀ᶠ i in H.st.U.f, Yard.year (catchEdge a b f) i = catchYear v f.shoot i :=
  Yard.year_hom ..

structure Hinged (H : Hedge M) (v : Viewer M) : Prop where
  openGuard : H.guard = Guard.any M
  bank : ∀ᶠ i in H.st.U.f, (M.bench i).S.Bank (H.region i)
  rich : ∀ᶠ i in H.st.U.f, (v.lamp i).eye.Rich

namespace Hinged

lemma onto (h : Hinged H v) (hab : a.Forward b) (f : a ⟶ b) :
    ∃ g : H.Arrow a.grain b.grain, catchEdge a b g = f := by
  have hh : ∀ᶠ i in H.st.U.f,
      ∃ g : Ent (M.R i) (M.bench i).A (a.grain.atom i) (b.grain.atom i),
      Car.mk ((v.lamp i).eye.map g.arr) = Yard.year f i ∧
      (M.bench i).s.Supports (H.region i) g.arr := by
    filter_upwards [Yard.safe f, h.bank, h.rich] with i hf hb hr
    obtain ⟨g, hg, hs⟩ := hr.onto_bank hb hf.room
    exact ⟨Car.mk g, hg, hs⟩
  obtain ⟨g, hg⟩ := H.st.U.eventually_exists.mp hh
  let e : H.Arrow a.grain b.grain := ⟨g, hab, hg.mono fun _ t => t.2, by
    rw [h.openGuard]
    exact .of_forall fun _ => trivial⟩
  refine ⟨e, Yard.year_ext ?_⟩
  filter_upwards [yearCatch (a := a) (b := b) e, hg] with i h1 h2
  exact h1.trans h2.1

lemma split (h : Hinged H v) (f : a ⟶ b) :
    f = 0 ∨ ∃ g : H.Arrow a.grain b.grain, catchEdge a b g = f :=
  or_iff_not_imp_left.mpr fun hf => h.onto (Yard.forward hf) f

universe u t
variable {C : Type u} [Category.{t} C] [Preadditive C]
    {F G : Yard H.st.U v H.region p ⥤ C} [F.Additive] [G.Additive]

lemma naturality (h : Hinged H v) {x : F.obj a ⟶ G.obj a}
    {y : F.obj b ⟶ G.obj b} (e : ∀ g,
    F.map (catchEdge a b g) ≫ y = x ≫ G.map (catchEdge a b g))
    (f : a ⟶ b) : F.map f ≫ y = x ≫ G.map f := by
  rcases h.split f with rfl | ⟨g, rfl⟩
  · simp
  exact e _

end Hinged

universe u₁ t₁ u₂ t₂

/-- Edge prescription. -/
structure Etch (H : Hedge M) (v : Viewer M) (p : Grain M.N → Prop)
    (C : Type u₁) [Category.{t₁} C] where
  obj : Yard H.st.U v H.region p → C
  edge (a b : Yard H.st.U v H.region p) :
    H.Arrow a.grain b.grain → (obj a ⟶ obj b)

namespace Etch
variable {C : Type u₁} [Category.{t₁} C] [Preadditive C]
  (x : Etch H v p C)

def Fits {T : Type u₂} [Category.{t₂} T] (k : C ⥤ T)
    (F : Yard H.st.U v H.region p ⥤ T)
    (e : ∀ a, k.obj (x.obj a) ≅ F.obj a) : Prop :=
  ∀ a b g, k.map (x.edge a b g) ≫ (e b).hom = (e a).hom ≫ F.map (catchEdge a b g)

/-- Equations on edges can be checked in targets where the prescription
verifiably factors through `Yard`. Only needed on forward pairs. -/
def Verified : Prop :=
  ∀ a b, a.Forward b → ∀ f g : x.obj a ⟶ x.obj b,
    (∀ (T : Type u₂) [Category.{t₂} T] [Preadditive T]
      (k : C ⥤ T) [k.Additive] (F : Yard H.st.U v H.region p ⥤ T) [F.Additive]
      (e), x.Fits k F e → k.map f = k.map g) → f = g

variable (h : Hinged H v)

open Classical in
def run (f : a ⟶ b) : x.obj a ⟶ x.obj b :=
  if e : f = 0 then 0 else x.edge a b (h.onto (Yard.forward e) f).choose

lemma run_zero : x.run h (0 : a ⟶ b) = 0 := dite_eq_left rfl

variable {x}
lemma Fits.run {T : Type u₂} [Category.{t₂} T] [Preadditive T]
    {k : C ⥤ T} [k.Additive] {F : Yard H.st.U v H.region p ⥤ T} [F.Additive]
    {e} (he : x.Fits k F e) (f : a ⟶ b) :
    k.map (x.run h f) ≫ (e b).hom = (e a).hom ≫ F.map f := by
  unfold Etch.run
  split
  · rename_i h0
    simp [h0]
  · rename_i h0
    rw [he, (h.onto (Yard.forward h0) f).choose_spec]

namespace Verified
variable (t : Verified.{u₁,t₁,u₂,t₂} x)
include t

lemma run_catch (g : H.Arrow a.grain b.grain) :
    x.run h (catchEdge a b g) = x.edge a b g := by
  apply t a b g.legal.width
  intro T _ _ k _ F _ e he
  rw [← cancel_mono (e b).hom, he.run, he]

def functor : Yard H.st.U v H.region p ⥤ C where
  obj := x.obj
  map := x.run h
  map_id a := by
    apply t _ _ (.refl _)
    intro T _ _ k _ F _ e he
    rw [← cancel_mono (e a).hom, he.run]
    simp
  map_comp {a b c} f g := by
    by_cases hf : f = 0
    · simp [hf, run_zero]
    by_cases hg : g = 0
    · simp [hg, run_zero]
    apply t _ _ ((Yard.forward hf).trans (Yard.forward hg))
    intro T _ _ k _ F _ e he
    rw [← cancel_mono (e c).hom, he.run, k.map_comp, Category.assoc, he.run,
      ← Category.assoc, he.run, Category.assoc, F.map_comp]

instance : (t.functor h).Additive where
  map_add {a b} f g := by
    change x.run h (f + g) = x.run h f + x.run h g
    by_cases hf : f = 0
    · simp [hf, run_zero]
    apply t _ _ (Yard.forward hf)
    intro T _ _ k _ F _ e he
    rw [← cancel_mono (e b).hom, he.run, k.map_add, Preadditive.add_comp, he.run, he.run,
      F.map_add, Preadditive.comp_add]

lemma map_catch (g : H.Arrow a.grain b.grain) :
    (t.functor h).map (catchEdge a b g) = x.edge a b g :=
  t.run_catch h g

end Verified
end Etch
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
