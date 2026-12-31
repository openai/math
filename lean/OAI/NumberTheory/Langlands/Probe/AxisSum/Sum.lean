module

public import OAI.NumberTheory.Langlands.Probe.MonCube
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Disjoint unions of probe axes correspond to products of monomial categories
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.AxisSum
open CategoryTheory

variable {ι κ G : Type} [AddCommGroup G] [LinearOrder G]
variable {d : ι → ℕ} {e : κ → ℕ} {x x' : ι → G} {y y' : κ → G} {a b : ι ⊕ κ → G}

def pair (m : Monom d x x') (n : Monom e y y') :
    Monom (Sum.elim d e) (Sum.elim x y) (Sum.elim x' y') where
  pow u := Sum.rec (motive := fun t => Fin (Sum.elim d e t + 1) → G) m.pow n.pow u
  nonneg
    | .inl i => m.nonneg i
    | .inr k => n.nonneg k
  degree
    | .inl i => m.degree i
    | .inr k => n.degree k

def fst (m : Monom (Sum.elim d e) a b) : Monom d (a ∘ Sum.inl) (b ∘ Sum.inl) where
  pow i := m.pow (.inl i)
  nonneg i := m.nonneg (.inl i)
  degree i := m.degree (.inl i)

def snd (m : Monom (Sum.elim d e) a b) : Monom e (a ∘ Sum.inr) (b ∘ Sum.inr) where
  pow k := m.pow (.inr k)
  nonneg k := m.nonneg (.inr k)
  degree k := m.degree (.inr k)

variable [IsOrderedAddMonoid G]
variable (G d e)

def join : (MonoLine G d × MonoLine G e) ⥤ MonoLine G (Sum.elim d e) where
  obj p := ⟨Sum.elim p.1.level p.2.level⟩
  map f := pair f.1 f.2
  map_id _ := Monom.ext <| by funext u; cases u <;> rfl
  map_comp _ _ := Monom.ext <| by funext u; cases u <;> rfl

def unjoin : MonoLine G (Sum.elim d e) ⥤ MonoLine G d × MonoLine G e where
  obj p := (⟨p.level ∘ Sum.inl⟩, ⟨p.level ∘ Sum.inr⟩)
  map m := (fst m, snd m)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem join_unjoin : join G d e ⋙ unjoin G d e = 𝟭 _ :=
  Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

theorem unjoin_join : unjoin G d e ⋙ join G d e = 𝟭 _ := by
  apply MonoLine.functor_ext
  · intro x; funext u; cases u <;> rfl
  · intro x y f; funext u; cases u <;> rfl

variable {G}

def monoL (y : κ → G) : MonoLine G d ⥤ MonoLine G (Sum.elim d e) :=
  Prod.sectL _ ⟨y⟩ ⋙ join G d e

def monoR (x : ι → G) : MonoLine G e ⥤ MonoLine G (Sum.elim d e) :=
  Prod.sectR ⟨x⟩ _ ⋙ join G d e

theorem monoL_level (y : κ → G) (x) :
    ((monoL d e y).obj x).level = Sum.elim x.level y := rfl
theorem monoR_level (x : ι → G) (y) :
    ((monoR d e x).obj y).level = Sum.elim x y.level := rfl

theorem monoL_powL (y : κ → G) {x x'} (f : x ⟶ x') (i) :
    MonoLine.pow ((monoL d e y).map f) (.inl i) = MonoLine.pow f i := rfl
theorem monoL_powR (y : κ → G) {x x'} (f : x ⟶ x') (k) :
    MonoLine.pow ((monoL d e y).map f) (.inr k) = 0 := rfl
theorem monoR_powL (x : ι → G) {y y'} (f : y ⟶ y') (i) :
    MonoLine.pow ((monoR d e x).map f) (.inl i) = 0 := rfl
theorem monoR_powR (x : ι → G) {y y'} (f : y ⟶ y') (k) :
    MonoLine.pow ((monoR d e x).map f) (.inr k) = MonoLine.pow f k := rfl

variable (x y)

set_option backward.isDefEq.respectTransparency.types false in
theorem monoL_cube (i : ι) {h : G} (hh : 0 ≤ h) :
    monCube d x i hh ⋙ monoL d e y =
      monCube (Sum.elim d e) (Sum.elim x y) (.inl i) hh := by
  apply MonoLine.functor_ext
  · intro s
    simp only [Functor.comp_obj, monoL_level, monCube_level, Koszul.level]
    funext u
    cases u with
    | inr k => simp
    | inl j =>
      obtain rfl | w := eq_or_ne j i
      · simp; rfl
      · simp [w]
  · intro s t f
    rw [Functor.comp_map]
    funext u
    cases u with
    | inr k => simp [monoL_powR]
    | inl j =>
      rw [monoL_powL]
      obtain rfl | w := eq_or_ne j i
      · rw [monCube_pow_here, monCube_pow_here]; rfl
      · simp [w]; rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem monoR_cube (i : κ) {h : G} (hh : 0 ≤ h) :
    monCube e y i hh ⋙ monoR d e x =
      monCube (Sum.elim d e) (Sum.elim x y) (.inr i) hh := by
  apply MonoLine.functor_ext
  · intro s
    simp only [Functor.comp_obj, monoR_level, monCube_level, Koszul.level]
    funext u
    cases u with
    | inl k => simp
    | inr j =>
      obtain rfl | w := eq_or_ne j i
      · simp; rfl
      · simp [w]
  · intro s t f
    rw [Functor.comp_map]
    funext u
    cases u with
    | inl k => simp [monoR_powL]
    | inr j =>
      rw [monoR_powR]
      obtain rfl | w := eq_or_ne j i
      · rw [monCube_pow_here, monCube_pow_here]; rfl
      · simp [w]; rfl

variable {x y}

abbrev lineL (y : κ → G) : Line G d ⥤ Line G (Sum.elim d e) := QFree.map (monoL d e y)
abbrev lineR (x : ι → G) : Line G e ⥤ Line G (Sum.elim d e) := QFree.map (monoR d e x)

variable (x y)

theorem lineL_obj :
    (lineL d e y).obj (bundle d x) = bundle _ (Sum.elim x y) := rfl
theorem lineR_obj :
    (lineR d e x).obj (bundle e y) = bundle _ (Sum.elim x y) := rfl

theorem lineL_cube (i : ι) {h : G} (hh : 0 ≤ h) :
    koszul d x i hh ⋙ lineL d e y = koszul (Sum.elim d e) (Sum.elim x y) (.inl i) hh := by
  rw [lineL, koszul_map_eq, monoL_cube]
  rfl

theorem lineR_cube (k : κ) {h : G} (hh : 0 ≤ h) :
    koszul e y k hh ⋙ lineR d e x = koszul (Sum.elim d e) (Sum.elim x y) (.inr k) hh := by
  rw [lineR, koszul_map_eq, monoR_cube]
  rfl

end OAI.NumberTheory.Langlands.Probe.AxisSum
