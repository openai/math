module

public import OAI.NumberTheory.Langlands.Probe.Koszul
public import OAI.NumberTheory.Langlands.Probe.Section
public import OAI.NumberTheory.Langlands.Cube.Core
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Cubical diagrams associated to homogeneous sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.SectCube
open CategoryTheory Line Cube

variable {ι G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
variable {d : ι → ℕ} {n : ℕ}

def span (u : Fin n → Sect G d) (s t : Vtx n) : Sect G d :=
  ∏ i, if s i = t i then 1 else u i

variable (u : Fin n → Sect G d)

@[simp] theorem span_self (s) : span u s s = 1 := by simp [span]

theorem span_mul {r s t : Vtx n} (h : r ≤ s) (h' : s ≤ t) :
    span u r s * span u s t = span u r t := by
  rw [span, span, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  obtain w | w := eq_or_ne (r i) (s i)
  · simp [w]
  · have aux (a b c : Bool) : a ≤ b → b ≤ c → a ≠ b → b = c := by
      cases a <;> cases b <;> cases c <;> decide
    have v := aux _ _ _ (h i) (h' i) w
    simp [v]

def level (x : ι → G) (s : Vtx n) : ι → G := x + (span u ⊥ s).deg

theorem deg_span (x : ι → G) {s t : Vtx n} (h : s ≤ t) :
    level u x t - level u x s = (span u s t).deg := by
  rw [level, level, ← span_mul u bot_le h, Sect.deg_mul]
  simp

def cube (x : ι → G) : Vtx n ⥤ Line G d where
  obj s := bundle d (level u x s)
  map {s t} f := (span u s t).map (deg_span u x fun i => (f i).le)
  map_id _ := poly_injective (by simp)
  map_comp f g := poly_injective (by
    erw [poly_comp, Sect.poly_map, Sect.poly_map, Sect.poly_map, ← Sect.code_mul]
    rw [span_mul u (fun i => (f i).le) (fun i => (g i).le)])

theorem cube_obj (x : ι → G) (s) :
    (cube u x).obj s = bundle d (level u x s) := rfl

@[simp] theorem poly_cube (x : ι → G) {s t} (f : s ⟶ t) :
    poly ((cube u x).map f) = (span u s t).code := 
  Sect.poly_map _ (deg_span u x fun i => (f i).le)

variable {x y z : ι → G}

def step (a : Sect G d) (h : y - x = a.deg) : cube u x ⟶ cube u y where
  app s := a.map (by simp [cube_obj, level, h])
  naturality _ _ f := poly_injective (by simp [mul_comm])

@[simp] theorem poly_step (a : Sect G d) (h : y - x = a.deg) (s) :
    poly ((step u a h).app s) = a.code := Sect.poly_map _ (by simp [cube_obj, level, h])

theorem step_comp (a b : Sect G d) (ha : y - x = a.deg) (hb : z - y = b.deg)
    (h : z - x = (a * b).deg) :
    step u a ha ≫ step u b hb = step u (a * b) h := by
  ext; exact poly_injective (by simp)

theorem step_one (x : ι → G) : step u 1 (by simp) = 𝟙 (cube u x) := by
  ext; exact poly_injective (by simp)

variable (w : Fin (n+1) → Sect G d)

theorem span_face (i : Fin (n+1)) (b c) (s t) :
    span w (face i b s) (face i c t) =
      (if b = c then 1 else w i) * span (w ∘ i.succAbove) s t := by
  rw [span, Fin.prod_univ_succAbove _ i]
  simp [face, span]

theorem level_face (x : ι → G) (i : Fin (n+1)) (b) (s) :
    level w x (face i b s) =
      level (w ∘ i.succAbove) (if b then x + (w i).deg else x) s := by
  have hb : (⊥ : Vtx (n+1)) = face i false ⊥ := by
    funext j
    induction j using i.succAboveCases with
    | _ => simp [face]
  rw [level, hb, span_face, level]
  cases b <;> simp [add_assoc]

end OAI.NumberTheory.Langlands.Probe.SectCube
