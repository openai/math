module

public import OAI.NumberTheory.Langlands.Probe.MonCube

/-!
# Scaling and translation of line exponents
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe
open CategoryTheory

/-- Independent nonnegative affine changes of each axis. -/
@[ext]
structure Affine (ι G H : Type) [AddCommGroup G] [LinearOrder G]
    [AddCommGroup H] [LinearOrder H] where
  scale : ι → G →+ H
  shift : ι → H
  nonneg : ∀ i {x}, 0 ≤ x → 0 ≤ scale i x

namespace Affine

variable {ι G H K : Type}
  [AddCommGroup G] [LinearOrder G] [AddCommGroup H] [LinearOrder H]
  [AddCommGroup K] [LinearOrder K]

def level (F : Affine ι G H) (x : ι → G) : ι → H :=
  fun i => F.scale i (x i) + F.shift i

@[simp] theorem level_apply (F : Affine ι G H) (x : ι → G) (i : ι) :
    F.level x i = F.scale i (x i) + F.shift i := rfl

@[simps]
def translate (v : ι → G) : Affine ι G G where
  scale _ := AddMonoidHom.id _
  shift := v
  nonneg _ _ h := h

@[simp]
theorem translate_level (v x : ι → G) : (translate v).level x = x + v := rfl

@[simps!]
def trans (F : Affine ι G H) (F' : Affine ι H K) : Affine ι G K where
  scale i := (F'.scale i).comp (F.scale i)
  shift := F'.level F.shift
  nonneg i _ h := F'.nonneg i (F.nonneg i h)

@[simp] theorem trans_level (F : Affine ι G H) (F' : Affine ι H K) (x : ι → G) :
    (F.trans F').level x = F'.level (F.level x) := by ext i; simp [add_assoc]

variable (F : Affine ι G H)

theorem level_add_axis (x : ι → G) (i : ι) (a : G) :
    F.level (x + axis i a) = F.level x + axis i (F.scale i a) := by
  ext j
  obtain rfl | h := eq_or_ne j i
  · simp [add_right_comm]
  · simp [h]

@[simps]
def monom {d : ι → ℕ} {x y : ι → G} (m : Monom d x y) :
    Monom d (F.level x) (F.level y) where
  pow i j := F.scale i (m.pow i j)
  nonneg i j := F.nonneg i (m.nonneg i j)
  degree i := by rw [← map_sum, m.degree, map_sub]; simp

variable [IsOrderedAddMonoid G] [IsOrderedAddMonoid H] [IsOrderedAddMonoid K]
variable (d : ι → ℕ)

def mono : MonoLine G d ⥤ MonoLine H d where
  obj x := ⟨F.level x.level⟩
  map m := F.monom m
  map_id _ := by
    refine Monom.ext ?_
    ext i j
    exact map_zero (F.scale i)
  map_comp m n := by
    refine Monom.ext ?_
    ext i j
    exact map_add (F.scale i) (MonoLine.pow m i j) (MonoLine.pow n i j)

@[simp] theorem mono_level (x) : ((F.mono d).obj x).level = F.level x.level := rfl

@[simp] theorem mono_pow {x y} (f : x ⟶ y) (i j) :
    MonoLine.pow ((F.mono d).map f) i j = F.scale i (MonoLine.pow f i j) := rfl

theorem mono_trans (F' : Affine ι H K) :
    (F.trans F').mono d = F.mono d ⋙ F'.mono d :=
  MonoLine.functor_ext (fun _ => trans_level _ _ _) (fun _ _ _ => rfl)

theorem mono_translate_zero :
    (translate (0 : ι → G)).mono d = 𝟭 _ :=
  MonoLine.functor_ext (fun x => add_zero x.level) (fun _ _ _ => rfl)

omit [IsOrderedAddMonoid G] [IsOrderedAddMonoid H] in
private theorem weight_map (i : ι) (h : G) (s j) :
    F.scale i (Koszul.weight d i h s j) = Koszul.weight d i (F.scale i h) s j := by
  cases hj : s j <;> simp [Koszul.weight, hj]

theorem mono_cube (x : ι → G) (i : ι) {h : G} (hh : 0 ≤ h) :
    monCube d x i hh ⋙ F.mono d = monCube d (F.level x) i (F.nonneg i hh) := by
  apply MonoLine.functor_ext
  · intro s
    simp only [Functor.comp_obj, mono_level, monCube_level, Koszul.level, level_add_axis,
      map_sum (F.scale i), weight_map]
  · intro s t f
    ext k j
    obtain rfl | e := eq_or_ne k i
    · simp [weight_map]
    · simp [e]

/-- Functor on lines induced by scaling and translation. -/
abbrev line : Line G d ⥤ Line H d := QFree.map (F.mono d)

theorem line_obj (x : ι → G) : (F.line d).obj (bundle d x) = bundle d (F.level x) := rfl

@[simp] theorem line_edge {x y} (m : Monom d x y) :
    (F.line d).map m.edge = (F.monom m).edge := QFree.map_gen (F.mono d) _

theorem line_cube (x : ι → G) (i : ι) {h : G} (hh : 0 ≤ h) :
    koszul d x i hh ⋙ F.line d = koszul d (F.level x) i (F.nonneg i hh) := by
  rw [line, koszul_map_eq, mono_cube]
  rfl

theorem line_trans (F' : Affine ι H K) :
    (F.trans F').line d = F.line d ⋙ F'.line d := by
  rw [line, mono_trans, QFree.map_comp]

theorem line_translate_zero :
    (translate (0 : ι → G)).line d = 𝟭 _ := by rw [line, mono_translate_zero, QFree.map_id]

end Affine
end OAI.NumberTheory.Langlands.Probe
