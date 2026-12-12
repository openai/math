module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.GAd

/-!
# Splitting a restricted product
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Modularity

noncomputable section

namespace R

open Filter Topology
open scoped Classical

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] (K : (i : ι) → Subgroup (G i))

/-- Extended by 1 outside S. -/
def onFinite (S : Finset ι) : ((i : S) → G i) →* RP K where
  toFun x := ⟨fun i => if h : i ∈ S then x ⟨i,h⟩ else 1, by
    filter_upwards [show ∀ᶠ i in cofinite, i ∉ S from by simp] with i hi
    simp [hi]⟩
  map_one' := by
    ext i
    change (if _ : i ∈ S then (1 : G i) else 1) = 1
    split <;> rfl
  map_mul' x y := by
    ext i
    let extend (z : (j : S) → G j) : G i := if h : i ∈ S then z ⟨i, h⟩ else 1
    change extend (x * y) = extend x * extend y
    by_cases h : i ∈ S <;> simp [extend, h]

@[simp] theorem onFinite_mem (S) (x) {i} (h : i ∈ S) :
    onFinite K S x i = x ⟨i,h⟩ := by
  change (if h : i ∈ S then x ⟨i, h⟩ else (1 : G i)) = _
  simp [h]

@[simp] theorem onFinite_notMem (S) (x) {i} (h : i ∉ S) :
    onFinite K S x i = 1 := by
  change (if h : i ∈ S then x ⟨i, h⟩ else (1 : G i)) = _
  simp [h]

@[simp] theorem away_apply {S i} (hi : i ∈ S) (x : away K S) :
    x.val i = 1 := (mem_away ..).mp x.property _ hi

theorem prAway_apply_notMem {S i} (hi : i ∉ S) (x) :
    (prAway K S x).val i = x i := by simp [mask_apply,hi]

variable [∀ i, TopologicalSpace (G i)] [Fact (∀ i, IsOpen (K i : Set (G i)))]

@[fun_prop] theorem continuous_onFinite (S) : Continuous (onFinite K S) := by
  apply continuous_of_eventually
  · intro i
    by_cases h : i ∈ S
    · simp only [onFinite_mem _ _ _ h]
      exact continuous_apply _
    · simp only [onFinite_notMem _ _ _ h]
      exact continuous_const
  · filter_upwards [show ∀ᶠ i in cofinite, i ∉ S from by simp] with i hi x; simp [hi]

variable [∀ i, IsTopologicalGroup (G i)]

def splitFinite (S : Finset ι) : RP K ≃ₜ* (away K S × ((i : S) → G i)) where
  toFun x := (prAway K S x, fun i => x i)
  invFun x := x.1.val * onFinite K S x.2
  left_inv x := by
    dsimp only
    ext i; by_cases h : i ∈ S <;> simp [mask_apply,h]
  right_inv x := by
    apply Prod.ext
    · ext i
      by_cases h : i ∈ S <;> simp [mask_apply,h]
    · funext i
      simp
  map_mul' x y := Prod.ext (map_mul (prAway K S) _ _) rfl
  continuous_toFun := (continuous_prAway K S).prodMk
    (continuous_pi fun i => RestrictedProduct.continuous_eval i.val)
  continuous_invFun := (continuous_subtype_val.comp continuous_fst).mul
    ((continuous_onFinite K S).comp continuous_snd)

@[simp] theorem splitFinite_fst (S x) :
    (splitFinite K S x).1 = prAway K S x := by rfl

@[simp] theorem splitFinite_snd (S x i) :
    (splitFinite K S x).2 i = x i := by rfl

theorem splitFinite_symm (S x) :
    (splitFinite K S).symm x = x.1.val * onFinite K S x.2 := by rfl

@[simp] theorem splitFinite_symm_mem (S x) {i} (h : i ∈ S) :
    (splitFinite K S).symm x i = x.2 ⟨i,h⟩ := by simp [splitFinite_symm,h]

@[simp] theorem splitFinite_symm_notMem (S x) {i} (h : i ∉ S) :
    (splitFinite K S).symm x i = x.1.val i := by simp [splitFinite_symm,h]

def splitOne (i : ι) : RP K ≃ₜ* (away K {i} × G i) where
  toFun x := (prAway K {i} x, x i)
  invFun x := x.1.val * single K i x.2
  left_inv x := by
    dsimp only
    ext j
    rcases eq_or_ne j i with rfl|h
    · simp [mask_apply]
    · simp [mask_apply,h]
  right_inv x := by
    apply Prod.ext
    · ext j
      rcases eq_or_ne j i with rfl|h
      · simp [mask_apply]
      · simp [mask_apply,h]
    · simp
  map_mul' x y := Prod.ext (map_mul (prAway K {i}) _ _) rfl
  continuous_toFun := (continuous_prAway K _).prodMk (RestrictedProduct.continuous_eval i)
  continuous_invFun := (continuous_subtype_val.comp continuous_fst).mul
    ((continuous_single K i).comp continuous_snd)

@[simp] theorem splitOne_fst (i x) : (splitOne K i x).1 = prAway K {i} x := by rfl

@[simp] theorem splitOne_snd (i x) : (splitOne K i x).2 = x i := by rfl

theorem splitOne_symm (i x) :
    (splitOne K i).symm x = x.1.val * single K i x.2 := by rfl

@[simp] theorem splitOne_symm_eq (i x) :
    (splitOne K i).symm x i = x.2 := by simp [splitOne_symm]

@[simp] theorem splitOne_symm_ne (i x) {j} (h : j ≠ i) :
    (splitOne K i).symm x j = x.1.val j := by simp [splitOne_symm,h]

end R

namespace GLAd

abbrev Away (S : Finset Nat.Primes) : Subgroup GLAd := R.away GLq.K S

abbrev splitAway (S : Finset Nat.Primes) :
    GLAd ≃ₜ* (Away S × ((q : S) → GLq q)) := R.splitFinite GLq.K S

end GLAd
