module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Roll

/-! # Checking seed equations on positive evaluations -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory Filter DG

variable {C A T : Type*}
  [Category* C] [Category* A] [Category* T]
  {G : Graph}

/-- Relation matching arrows between realized seeds to arrows between
their raw values at a test input. -/
structure Scan (x : G.Rep C) (R : Roll G T A) where
  sees {i j : G.Obj} (t : T) (f : x.obj i ⟶ x.obj j)
    (v : R.obj i t ⟶ R.obj j t) : Prop

variable {x : G.Rep C} {R : Roll G T A}

namespace Scan

def Tracks (s : Scan x R) (l : Filter T) {i j : G.Obj} (f : x.obj i ⟶ x.obj j)
    (v : ∀ t, R.obj i t ⟶ R.obj j t) :=
  ∀ᶠ t in l, s.sees t f (v t)

variable [Preadditive C] [Preadditive A]

structure Good (s : Scan x R) : Prop where
  refl {i t} : R.live i t → s.sees (i:=i) t (𝟙 _) (𝟙 _)
  stroke {i j} (e : G.edge i j) {t} : R.live i t → R.live j t →
    s.sees t (x.map e) (R.stroke e t)
  zero {i j t} : R.live i t → R.live j t → s.sees (i:=i) (j:=j) t 0 0
  add {i j t f g a b} : s.sees (i:=i) (j:=j) t f a → s.sees t g b → s.sees t (f+g) (a+b)
  seq {i j k t f g a b} : s.sees (i:=i) (j:=j) t f a →
    s.sees (i:=j) (j:=k) t g b → s.sees t (f ≫ g) (a ≫ b)
  inv {i j t} {f : x.obj i ≅ x.obj j} {a : R.obj i t ≅ R.obj j t} :
    s.sees t f.hom a.hom → s.sees t f.inv a.inv

structure Detects (s : Scan x R) (l : Filter T) : Prop extends s.Good where
  live (i) : ∀ᶠ t in l, R.live i t
  eq {i j} {f g : x.obj i ⟶ x.obj j} :
    (∀ᶠ t in l, ∃ a, s.sees t f a ∧ s.sees t g a) → f = g
  iso {i j} {f : x.obj i ⟶ x.obj j} :
    (∀ᶠ t in l, ∃ a, s.sees t f a ∧ IsIso a) → IsIso f

end Scan

variable {D : Type*} [Category* D]

namespace Roll.Frame

variable {F : A ⥤ D} {V : C ⥤ (T ⥤ D)}

def leg (a : (R.post F).Frame (x.post V)) (i : G.Obj) (t : T) (b : R.live i t) :
    (V.obj (x.obj i)).obj t ≅ F.obj (R.obj i t) :=
  (a.vertex i).iso t b

/-- Scan from a frame on a realization of raw coefficients. -/
def scan (a : (R.post F).Frame (x.post V)) : Scan x R where
  sees {i j} t f v := ∃ (b : R.live i t) (c : R.live j t),
    (V.map f).app t ≫ (a.leg j t c).hom =
    (a.leg i t b).hom ≫ F.map v

variable [Preadditive C] [Preadditive A] [Preadditive D]
  [F.Additive] (a : (R.post F).Frame (x.post V))

theorem scan_good
    (add : ∀ t, (V ⋙ (evaluation T D).obj t).Additive) :
    a.scan.Good where
  refl {i t} h := by
    refine ⟨h,h,?_⟩
    simp
  zero {i j t} b c := by
    refine ⟨b,c,?_⟩
    have z : (V.map (0 : x.obj i ⟶ x.obj j)).app t = 0 :=
      (V ⋙ (evaluation T D).obj t).map_zero _ _
    rw [z,Functor.map_zero]
    simp
  stroke e _ b c := ⟨b,c,a.naturality e _ b c⟩
  add {i j t f g u v} := by
    rintro ⟨b,c,h⟩ ⟨_,_,k⟩
    refine ⟨b,c,?_⟩
    have z : (V.map (f+g)).app t = (V.map f).app t + (V.map g).app t :=
      (V ⋙ (evaluation T D).obj t).map_add
    rw [z,Functor.map_add,Preadditive.add_comp,Preadditive.comp_add,h,k]
  seq := by
    rintro _ _ _ _ _ _ _ _ ⟨b,c,h⟩ ⟨_,d,k⟩
    refine ⟨b,d,?_⟩
    rw [V.map_comp, NatTrans.comp_app, Category.assoc,k, ← Category.assoc,h,
        Category.assoc,F.map_comp]
  inv {i j t f v} := by
    rintro ⟨b,c,h⟩
    refine ⟨c,b,?_⟩
    rw [← cancel_mono (F.map v.hom), Category.assoc, ← h, ← Category.assoc,
      ← NatTrans.comp_app, ← V.map_comp]
    simp

theorem scan_detects {l : Filter T}
    (add : ∀ t, (V ⋙ (evaluation T D).obj t).Additive)
    (high : ∀ i, ∀ᶠ t in l, R.live i t)
    (faithful : ∀ {i j} (f g : x.obj i ⟶ x.obj j),
      (∀ᶠ t in l, (V.map f).app t = (V.map g).app t) → f = g)
    (iso : ∀ {i j} (f : x.obj i ⟶ x.obj j),
      (∀ᶠ t in l, IsIso ((V.map f).app t)) → IsIso f) :
    a.scan.Detects l where
  toGood := a.scan_good add
  live := high
  eq h := faithful _ _ (h.mono (by
    rintro t ⟨_,⟨_,b,h⟩,_,_,k⟩
    exact (cancel_mono ((a.leg _ _ b).hom)).mp (h.trans k.symm)))
  iso h := iso _ (h.mono (by
    rintro t ⟨_,⟨_,b,h⟩,u⟩
    rw [← Category.comp_id ((V.map _).app t), ← (a.leg _ _ b).hom_inv_id,
      ← Category.assoc, h]
    infer_instance))

end Roll.Frame
end OAI.NumberTheory.Langlands.LatticeModifications
