module

public import OAI.NumberTheory.Langlands.Tensor.Sheet.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

@[expose] public section
noncomputable section

/-! # Interchange of sheet operations -/

namespace OAI.NumberTheory.Langlands.Tensor.Sheet

variable {X Y Z A B C : Type}

section Support

@[simp] theorem support_singleton (a : A) :
    (singleton (X := X) a).support = ∅ := by
  rw [singleton, support_mk]; ext; simp [Format.mem_support]

@[simp] theorem support_one [One A] :
    (1 : Sheet X A).support = ∅ :=
  support_singleton _

@[simp] theorem support_map (x : Sheet X A) (f : A → B) :
    (x.map f).support = x.support :=
  support_mk ..

@[simp] theorem support_shift (x : Sheet X A) (c : ℝ) :
    (x.shift c).support = x.support :=
  support_mk ..

@[simp] theorem support_scale (x : Sheet X A) (c : ℝ) :
    (x.scale c).support = x.support :=
  support_mk ..

theorem support_place (x : Sheet X A) (φ : X → Y) [DecidableEq Y] :
    (x.place φ).support = x.support.image φ := by
  rw [place, support_mk]
  ext y
  simp only [SFormat.map_fmt, Format.mem_support, Format.map_eqAt, support,
    Finset.mem_image]
  constructor
  · rintro ⟨i, j, ne⟩
    obtain ⟨z, h⟩ := not_forall.mp ne
    exact ⟨z, ⟨i, j, (Classical.not_imp.mp h).2⟩, (Classical.not_imp.mp h).1⟩
  · rintro ⟨z, ⟨i, j, ne⟩, e⟩
    exact ⟨i, j, fun h => ne (h z e)⟩

theorem support_zipWith {x : Sheet X A} {y : Sheet X B} {s : Finset X}
    (hx : x.support ⊆ s) (hy : y.support ⊆ s) {f : A → B → C} :
    (x.zipWith y f).support ⊆ s := by
  rw [zipWith, support_mk]
  exact Format.on_iff.mp (fun _ h _ _ =>
    ⟨Format.on_iff.mpr hx h .., Format.on_iff.mpr hy h ..⟩)

theorem support_mul [Mul A] {x y : Sheet X A} {s : Finset X}
    (hx : x.support ⊆ s) (hy : y.support ⊆ s) : (x * y).support ⊆ s :=
  support_zipWith hx hy

end Support
section Values

@[simp] theorem values_singleton (a : A) :
    (singleton (X := X) a).values = {a} := by
  rw [singleton, values_mk, Set.range_const]

@[simp] theorem values_one [One A] :
    (1 : Sheet X A).values = {1} :=
  values_singleton _

@[simp] theorem values_map (x : Sheet X A) (f : A → B) :
    (x.map f).values = f '' x.values := by
  rw [map, values_mk]
  exact Set.range_comp ..

@[simp] theorem values_shift (x : Sheet X A) (c : ℝ) :
    (x.shift c).values = x.values :=
  values_mk ..

@[simp] theorem values_scale (x : Sheet X A) (c : ℝ) :
    (x.scale c).values = x.values :=
  values_mk ..

@[simp] theorem values_place (x : Sheet X A) (φ : X → Y) :
    (x.place φ).values = x.values :=
  values_mk ..

theorem values_zipWith (x : Sheet X A) (y : Sheet X B) (f : A → B → C) :
    (x.zipWith y f).values = Set.image2 f x.values y.values := by
  rw [zipWith, values_mk]
  ext c
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact ⟨(i, j), rfl⟩

theorem values_mul [Mul A] (x y : Sheet X A) :
    (x * y).values = Set.image2 (· * ·) x.values y.values :=
  values_zipWith ..

end Values

/-! ## Maps of placements -/

theorem place_congr (x : Sheet X A) {φ ψ : X → Y}
    (h : ∀ z ∈ x.support, φ z = ψ z) :
    x.place φ = x.place ψ := by
  unfold place
  congr 1
  refine SFormat.ext ?_ (fun _ => rfl)
  intro y i j
  exact forall_congr' fun z => by
    by_cases hz : z ∈ x.support
    · rw [h z hz]
    · exact iff_of_true (fun _ => x.shape.fmt.on_support hz ..)
        (fun _ => x.shape.fmt.on_support hz ..)

@[simp] theorem place_id (x : Sheet X A) : x.place id = x := by
  induction x using inductionOn
  rw [place_mk]
  congr 1
  refine SFormat.ext (fun _ _ _ => ?_) (fun _ => rfl)
  simp

theorem _root_.OAI.NumberTheory.Langlands.Tensor.SFormat.map_map (s : SFormat X A) (φ : X → Y) (ψ : Y → Z) :
    (s.map φ).map ψ = s.map (fun z => ψ (φ z)) := by
  refine SFormat.ext (fun _ _ _ => ?_) (fun _ => rfl)
  constructor
  · exact fun h z e => h (φ z) e z rfl
  · exact fun h y e z d => h z ((congrArg ψ d).trans e)

theorem place_place (x : Sheet X A) (φ : X → Y) (ψ : Y → Z) :
    (x.place φ).place ψ = x.place (fun z => ψ (φ z)) := by
  induction x using inductionOn
  simp only [place_mk, SFormat.map_map]

@[simp] theorem place_singleton (a : A) (φ : X → Y) :
    (singleton a).place φ = singleton a := by
  rw [singleton, place_mk, singleton]
  congr 1
  exact SFormat.ext (fun _ _ _ => by simp) (fun _ => rfl)

@[simp] theorem place_one [One A] (φ : X → Y) :
    (1 : Sheet X A).place φ = 1 :=
  place_singleton ..

theorem place_map (x : Sheet X A) (f : A → B) (φ : X → Y) :
    (x.map f).place φ = (x.place φ).map f := by
  rw [map, place_mk, place, map_mk]

theorem place_zipWith (x : Sheet X A) (y : Sheet X B) (f : A → B → C) (φ : X → Y) :
    (x.zipWith y f).place φ = (x.place φ).zipWith (y.place φ) f := by
  rw [zipWith, place_mk, place, place, zipWith_mk]
  congr 1
  exact SFormat.ext (fun _ _ _ => by simp only [SFormat.map_fmt, SFormat.prod_fmt,
    Format.map_eqAt, Format.prod_eqAt, forall_and]) (fun _ => rfl)

theorem place_mul [Mul A] (x y : Sheet X A) (φ : X → Y) :
    (x * y).place φ = x.place φ * y.place φ :=
  place_zipWith ..

theorem place_shift (x : Sheet X A) (c : ℝ) (φ : X → Y) :
    (x.shift c).place φ = (x.place φ).shift c := by
  rw [shift, place_mk, place, shift_mk]; rfl

theorem place_scale (x : Sheet X A) (c : ℝ) (φ : X → Y) :
    (x.scale c).place φ = (x.place φ).scale c := by
  rw [scale, place_mk, place, scale_mk]; rfl

/-! ## Shifts -/

@[simp] theorem shift_zero (x : Sheet X A) : x.shift 0 = x := by
  induction x using inductionOn
  rw [shift_mk]
  congr 1
  exact SFormat.ext (fun _ _ _ => Iff.rfl) (fun _ => add_zero _)

theorem shift_shift (x : Sheet X A) (a b : ℝ) :
    (x.shift a).shift b = x.shift (a + b) := by
  induction x using inductionOn
  simp only [shift_mk]
  congr 1
  exact SFormat.ext (fun _ _ _ => Iff.rfl) (fun _ => add_assoc ..)

theorem map_shift (x : Sheet X A) (c : ℝ) (f : A → B) :
    (x.shift c).map f = (x.map f).shift c := by
  rw [shift, map_mk, map, shift_mk]

theorem zipWith_shift_right (x : Sheet X A) (y : Sheet X B) (c : ℝ) (f : A → B → C) :
    x.zipWith (y.shift c) f = (x.zipWith y f).shift c := by
  induction x using inductionOn
  induction y using inductionOn
  simp only [shift_mk, zipWith_mk]
  congr 1
  exact SFormat.ext (fun _ _ _ => Iff.rfl) (fun _ => (add_assoc ..).symm)

theorem zipWith_shift_left (x : Sheet X A) (y : Sheet X B) (c : ℝ) (f : A → B → C) :
    (x.shift c).zipWith y f = (x.zipWith y f).shift c := by
  rw [zipWith_comm, zipWith_shift_right, zipWith_comm]

theorem shift_mul [Mul A] (x y : Sheet X A) (c : ℝ) :
    x.shift c * y = (x * y).shift c :=
  zipWith_shift_left ..

theorem mul_shift [Mul A] (x y : Sheet X A) (c : ℝ) :
    x * y.shift c = (x * y).shift c :=
  zipWith_shift_right ..

/-! ## Scales -/

@[simp] theorem scale_singleton (a : A) (c : ℝ) :
    (singleton (X := X) a).scale c = singleton a := by
  rw [singleton, scale_mk]
  congr 1
  exact SFormat.ext (fun _ _ _ => Iff.rfl) (fun _ => mul_zero _)

@[simp] theorem one_scale [One A] (c : ℝ) :
    (1 : Sheet X A).scale c = 1 :=
  scale_singleton ..

@[simp] theorem scale_one (x : Sheet X A) : x.scale 1 = x := by
  induction x using inductionOn
  rw [scale_mk]
  congr 1
  exact SFormat.ext (fun _ _ _ => Iff.rfl) (fun _ => one_mul _)

theorem scale_scale (x : Sheet X A) (a b : ℝ) :
    (x.scale a).scale b = x.scale (b * a) := by
  induction x using inductionOn
  simp only [scale_mk]
  congr 1
  exact SFormat.ext (fun _ _ _ => Iff.rfl) (fun _ => (mul_assoc ..).symm)

theorem scale_map (x : Sheet X A) (f : A → B) (c : ℝ) :
    (x.map f).scale c = (x.scale c).map f := by
  rw [map, scale_mk, scale, map_mk]

theorem scale_shift (x : Sheet X A) (a b : ℝ) :
    (x.shift a).scale b = (x.scale b).shift (b * a) := by
  rw [shift, scale_mk, scale, shift_mk]
  congr 1
  exact SFormat.ext (fun _ _ _ => Iff.rfl) (fun _ => mul_add ..)

theorem scale_zipWith (x : Sheet X A) (y : Sheet X B) (f : A → B → C) (c : ℝ) :
    (x.zipWith y f).scale c = (x.scale c).zipWith (y.scale c) f := by
  rw [zipWith, scale_mk, scale, scale, zipWith_mk]
  congr 1
  exact SFormat.ext (fun _ _ _ => Iff.rfl) (fun _ => mul_add ..)

theorem scale_mul [Mul A] (x y : Sheet X A) (c : ℝ) :
    (x * y).scale c = x.scale c * y.scale c :=
  scale_zipWith ..

end OAI.NumberTheory.Langlands.Tensor.Sheet

/-! ## Maps through products -/

namespace OAI.NumberTheory.Langlands.Tensor.Sheet

variable {X Y A B : Type} {F : Type*}

theorem map_mul_of [Mul A] [Mul B] (x y : Sheet X A) (f : A → B)
    (h : ∀ a ∈ x.values, ∀ b ∈ y.values, f (a * b) = f a * f b) :
    (x * y).map f = x.map f * y.map f := by
  rw [mul_def, mul_def, map_zipWith, zipWith_map_left, zipWith_map_right]
  exact zipWith_congr _ _ h

section

variable [Monoid A] [Monoid B] [FunLike F A B] [MonoidHomClass F A B]

theorem map_one_hom (f : F) :
    (1 : Sheet X A).map f = 1 := by
  rw [one_def, map_singleton, map_one]; rfl

theorem map_mul_hom (x y : Sheet X A) (f : F) :
    (x * y).map f = x.map f * y.map f :=
  map_mul_of x y f fun _ _ _ _ => map_mul ..

def mapHom (f : F) : Sheet X A →* Sheet X B where
  toFun x := x.map f
  map_one' := map_one_hom f
  map_mul' x y := map_mul_hom x y f

def placeHom (φ : X → Y) : Sheet X A →* Sheet Y A where
  toFun x := x.place φ
  map_one' := place_one φ
  map_mul' x y := place_mul x y φ

def scaleHom (c : ℝ) : Sheet X A →* Sheet X A where
  toFun x := x.scale c
  map_one' := one_scale c
  map_mul' x y := scale_mul x y c

theorem map_list_prod_hom (l : List (Sheet X A)) (f : F) :
    l.prod.map f = (l.map fun x => x.map f).prod :=
  map_list_prod (mapHom f) l

theorem place_list_prod (l : List (Sheet X A)) (φ : X → Y) :
    l.prod.place φ = (l.map fun x => x.place φ).prod :=
  map_list_prod (placeHom φ) l

theorem scale_list_prod (l : List (Sheet X A)) (c : ℝ) :
    l.prod.scale c = (l.map fun x => x.scale c).prod :=
  map_list_prod (scaleHom c) l

theorem support_list_prod {l : List (Sheet X A)} {t : Finset X}
    (h : ∀ x ∈ l, x.support ⊆ t) : l.prod.support ⊆ t := by
  induction l with
  | nil => simp
  | cons x l ih => exact support_mul (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

end

variable [CommMonoid A] [CommMonoid B]
variable {ι : Type*} (s : Finset ι) (x : ι → Sheet X A)

theorem map_prod_hom [FunLike F A B] [MonoidHomClass F A B] (f : F) :
    (∏ i ∈ s, x i).map f = ∏ i ∈ s, (x i).map f :=
  map_prod (mapHom f) x s

theorem place_prod (φ : X → Y) :
    (∏ i ∈ s, x i).place φ = ∏ i ∈ s, (x i).place φ :=
  map_prod (placeHom φ) x s

theorem scale_prod (c : ℝ) :
    (∏ i ∈ s, x i).scale c = ∏ i ∈ s, (x i).scale c :=
  map_prod (scaleHom c) x s

theorem support_prod {t : Finset X} (h : ∀ i ∈ s, (x i).support ⊆ t) :
    (∏ i ∈ s, x i).support ⊆ t :=
  Finset.prod_induction x (fun u => u.support ⊆ t) (fun _ _ => support_mul)
    (by simp) h

end OAI.NumberTheory.Langlands.Tensor.Sheet

/-! ## Single legs -/

namespace OAI.NumberTheory.Langlands.Tensor

variable {X Y A α : Type}

theorem SFormat.map_single (x : X) (σ : α → ℝ) (φ : X → Y) :
    (single x σ).map φ = .single (φ x) σ := by
  refine ext (fun y i j => ?_) (fun _ => rfl)
  simp only [map_fmt, single_fmt, Format.map_eqAt, Format.single_eqAt]
  exact ⟨fun h e => h x e.symm rfl, fun h z e g => h (g ▸ e.symm)⟩

namespace Sheet

variable [Countable α]

theorem support_single {t : Finset X} {x : X} (hx : x ∈ t) {σ : α → ℝ} {v : α → A} :
    (mk (.single x σ) v).support ⊆ t := by
  rw [support_mk, SFormat.single_fmt, ← Format.on_iff]
  intro y hy i j
  exact (Format.single_eqAt ..).mpr (fun e => False.elim (hy (e ▸ hx)))

theorem place_single (x : X) (σ : α → ℝ) (v : α → A) (φ : X → Y) :
    (mk (.single x σ) v).place φ = mk (.single (φ x) σ) v := by
  rw [place_mk, SFormat.map_single]

end Sheet
end OAI.NumberTheory.Langlands.Tensor
