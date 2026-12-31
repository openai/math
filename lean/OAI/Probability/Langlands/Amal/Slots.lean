module

public import OAI.Probability.Langlands.Amal.Rotor

/-!
# Slots on a palette

Direct sum of one-color monoids. Any unused colors can be omitted.
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

structure Slots (Λ κ : Type) where
  row : κ → Rotor Λ
  finite : Set.Finite {i | row i ≠ 1}

namespace Slots

variable {Λ κ κ' κ'' : Type}

@[ext] theorem ext {x y : Slots Λ κ} (h : ∀ i, x.row i = y.row i) : x = y := by
  cases x; cases y; congr
  exact funext h

def colors (x : Slots Λ κ) : Set κ := {i | x.row i ≠ 1}

theorem row_out {x : Slots Λ κ} {i} (h : i ∉ x.colors) : x.row i = 1 := not_not.mp h

variable {x y : Slots Λ κ} {s : Set κ}

theorem colors_subset : x.colors ⊆ s ↔ ∀ i ∉ s, x.row i = 1 :=
  ⟨fun h _ hi => row_out fun he => hi (h he),
   fun h i hx => by_contra fun hi => hx (h i hi)⟩

theorem mk_fin {r : κ → Rotor Λ} (hs : s.Finite) (h : ∀ i ∉ s, r i = 1) :
    Set.Finite {i | r i ≠ 1} :=
  hs.subset fun i hx => by_contra fun hi => hx (h i hi)

instance : One (Slots Λ κ) :=
  ⟨⟨fun _ => 1, by simp⟩⟩

instance : Mul (Slots Λ κ) where
  mul x y := ⟨fun i => x.row i * y.row i, mk_fin (x.finite.union y.finite) (by
    intro i hi
    rw [row_out (fun h => hi (.inl h)), row_out (fun h => hi (.inr h)), mul_one])⟩

@[simp] theorem row_one (i) : (1 : Slots Λ κ).row i = 1 := rfl

@[simp] theorem row_mul (x y : Slots Λ κ) (i) : (x*y).row i = x.row i * y.row i := rfl

instance : Monoid (Slots Λ κ) where
  one_mul _ := ext fun _ => one_mul _
  mul_one _ := ext fun _ => mul_one _
  mul_assoc _ _ _ := ext fun _ => mul_assoc _ _ _

def project (i : κ) : Slots Λ κ →* Rotor Λ :=
  ⟨⟨fun x => x.row i, rfl⟩, fun _ _ => rfl⟩

@[simp] theorem project_apply (i) (x : Slots Λ κ) : project i x = x.row i := rfl

open Classical in
def single (i : κ) : Rotor Λ →* Slots Λ κ where
  toFun r := ⟨fun c => if c = i then r else 1, mk_fin (Set.finite_singleton i)
    (fun _ h => ite_eq_right h)⟩
  map_one' := ext fun _ => by simp
  map_mul' _ _ := ext fun c => by
    rw [row_mul]
    by_cases c = i <;> simp [*]

open Classical in
theorem row_single (i : κ) (r : Rotor Λ) (c) :
    (single i r).row c = if c = i then r else 1 := rfl

@[simp] theorem row_single_eq (i : κ) (r : Rotor Λ) : (single i r).row i = r := by
  simp [row_single]

theorem row_single_ne {i c : κ} (h : c ≠ i) (r : Rotor Λ) :
    (single i r).row c = 1 := by
  simp [row_single, h]

def read (f : κ ↪ κ') : Slots Λ κ' →* Slots Λ κ where
  toFun x := ⟨fun i => x.row (f i), x.finite.preimage f.injective.injOn⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem row_read (f : κ ↪ κ') (x : Slots Λ κ') (i) :
    (read f x).row i = x.row (f i) := rfl

variable (f : κ ↪ κ')

@[no_expose] def color : Slots Λ κ →* Slots Λ κ' where
  toFun x := ⟨Function.extend f x.row (fun _ => 1), mk_fin (x.finite.image f) (by
    intro i hi
    by_cases hi' : i ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hi'
      rw [f.injective.extend_apply]
      exact row_out fun h => hi ⟨_, h, rfl⟩
    rw [Function.extend_apply' _ _ _ hi'])⟩
  map_one' := ext fun i => by
    by_cases hi : i ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hi; simp [f.injective.extend_apply]
    simp [Function.extend_apply' _ _ _ hi]
  map_mul' _ _ := ext fun i => by
    by_cases hi : i ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hi; simp [f.injective.extend_apply]
    simp [Function.extend_apply' _ _ _ hi]

@[simp] theorem row_color (x : Slots Λ κ) (i) : (color f x).row (f i) = x.row i := by
  simp [color, f.injective.extend_apply]

theorem row_out_color (x : Slots Λ κ) {i} (hi : i ∉ Set.range f) :
    (color f x).row i = 1 := by
  simp [color, Function.extend_apply' _ _ _ hi]

theorem eq_color {x : Slots Λ κ'} {y : Slots Λ κ}
    (hin : ∀ i, x.row (f i) = y.row i)
    (hout : ∀ i ∉ Set.range f, x.row i = 1) : x = color f y :=
  ext fun i => by
    by_cases hi : i ∈ Set.range f
    · obtain ⟨k,rfl⟩ := hi; rw [hin, row_color]
    rw [hout i hi, row_out_color _ _ hi]

@[simp] theorem read_color (x : Slots Λ κ) : read f (color f x) = x :=
  ext (row_color f x)

theorem color_read {x : Slots Λ κ'} (hx : x.colors ⊆ Set.range f) :
    color f (read f x) = x :=
  (eq_color f (fun _ => rfl) (colors_subset.mp hx)).symm

@[simp] theorem color_single (i) (r : Rotor Λ) :
    color f (single i r) = single (f i) r := by
  symm
  apply eq_color
  · intro j
    by_cases h : j = i
    · simp [h]
    rw [row_single_ne (fun he => h (f.injective he)), row_single_ne h]
  · intro _ hk; exact row_single_ne (fun h => hk ⟨_, h.symm⟩) _

@[simp] theorem color_refl (x : Slots Λ κ) : color (.refl _) x = x :=
  ext (row_color (.refl _) x)

theorem color_trans (g : κ' ↪ κ'') (x : Slots Λ κ) :
    color (f.trans g) x = color g (color f x) := by
  symm
  apply eq_color
  · simp
  · intro i hi
    by_cases hi' : i ∈ Set.range g
    · obtain ⟨k,rfl⟩ := hi'
      rw [row_color]
      apply row_out_color
      rintro ⟨_,rfl⟩
      exact hi ⟨_,rfl⟩
    exact row_out_color _ _ hi'

def place (a : κ → ℕ ↪ ℕ) : Slots Λ κ →* Slots Λ κ where
  toFun x := ⟨fun i => Rotor.place (a i) (x.row i), mk_fin x.finite (by
    intro i hi
    rw [row_out hi, map_one])⟩
  map_one' := ext fun i => map_one (Rotor.place (a i))
  map_mul' _ _ := ext fun i => map_mul (Rotor.place (a i)) _ _

@[simp] theorem row_place (a : κ → ℕ ↪ ℕ) (x : Slots Λ κ) (i) :
    (place a x).row i = Rotor.place (a i) (x.row i) := rfl

@[simp] theorem place_refl (x : Slots Λ κ) :
    place (fun _ => .refl _) x = x :=
  ext fun _ => Rotor.place_refl _

theorem place_trans (a b : κ → ℕ ↪ ℕ) (x : Slots Λ κ) :
    place (fun i => (a i).trans (b i)) x = place b (place a x) :=
  ext fun _ => Rotor.place_trans _ _ _

@[simp] theorem place_single (a : κ → ℕ ↪ ℕ) (i) (r : Rotor Λ) :
    place a (single i r) = single i (Rotor.place (a i) r) :=
  ext fun c => by by_cases c = i <;> simp [row_single, *]

theorem place_color (a : κ' → ℕ ↪ ℕ) (x : Slots Λ κ) :
    place a (color f x) = color f (place (fun i => a (f i)) x) :=
  eq_color f (fun i => by simp) fun _ h => by rw [row_place, row_out_color _ _ h, map_one]

theorem place_comm {a b : κ → ℕ ↪ ℕ}
    (h : ∀ i, Disjoint (Set.range (a i)) (Set.range (b i))) (x y : Slots Λ κ) :
    place a x * place b y = place b y * place a x :=
  ext fun i => (Rotor.place_on _ _).comm (Rotor.place_on _ _) (h i)

theorem unit_synth (r : κ → (Rotor Λ)ˣ) (hr : Set.Finite {i | r i ≠ 1}) :
    ∃ p : (Slots Λ κ)ˣ, ∀ i, p.val.row i = (r i).val := by
  have hr' : ∀ i ∉ {i | r i ≠ 1}, r i = 1 := fun _ h => not_not.mp h
  let p : Slots Λ κ := ⟨fun i => (r i).val, mk_fin hr (fun i h => by simp [hr' i h])⟩
  let q : Slots Λ κ := ⟨fun i => (r i)⁻¹.val, mk_fin hr (fun i h => by simp [hr' i h])⟩
  exact ⟨⟨p, q, ext fun i => (r i).val_inv, ext fun i => (r i).inv_val⟩, fun _ => rfl⟩

end Slots

end OAI.Probability.Langlands.Amal
