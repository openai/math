module

public import OAI.NumberTheory.Langlands.GField.Restrict

/-!
# Lifting label sets

The full set of lifts, its cardinality and basic functoriality.
-/

public noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.MonoidHom
open _root_.MonoidHom

variable {G H : Type*} [Group G] [Group H] (f : G →* H)

/-- A section identifies the preimage over any subset with kernel times subset. -/
def preimageEquivKerProd (hf : Function.Surjective f) (S : Set H) :
    (f ⁻¹' S) ≃ f.ker × S :=
  let u x := (hf x).choose
  have hu x : f (u x) = x := (hf x).choose_spec
  { toFun := fun g => (⟨g.val * (u (f g.val))⁻¹, by simp [hu]⟩, ⟨_, g.property⟩)
    invFun := fun (g, x) => ⟨g.val * u x.val, by
      rw [Set.mem_preimage, map_mul, mem_ker.mp g.property, one_mul, hu]
      exact x.property⟩
    left_inv := fun _ => Subtype.ext (inv_mul_cancel_right ..)
    right_inv := fun (g, x) =>
      have hx : f (g.val * u x.val) = x.val := by
        rw [map_mul, mem_ker.mp g.property, one_mul, hu]
      Prod.ext (Subtype.ext (show _ * (u (f (g.val * u x.val)))⁻¹ = g.val by
        rw [hx, mul_inv_cancel_right])) (Subtype.ext hx) }

variable {f}

lemma card_preimage_mul (hf : Function.Surjective f) (S : Set H) :
    Nat.card (f ⁻¹' S) * Nat.card H = Nat.card S * Nat.card G := by
  have h := Nat.card_congr (f.preimageEquivKerProd hf Set.univ)
  rw [Set.preimage_univ, Nat.card_prod, Nat.card_univ, Nat.card_univ] at h
  rw [Nat.card_congr (f.preimageEquivKerProd hf S), Nat.card_prod, h]
  ac_rfl

lemma card_fiber_mul (hf : Function.Surjective f) (h : H) :
    Nat.card {g // f g = h} * Nat.card H = Nat.card G := by
  change Nat.card (f ⁻¹' {h}) * _ = _
  rw [card_preimage_mul hf, Nat.card_unique, one_mul]

end OAI.NumberTheory.Langlands.MonoidHom

namespace OAI.NumberTheory.Langlands.GField

variable {K₀ K₁ K : GField}

open Classical in
/-- Full lift of a label set under restriction. -/
def lifts (h : K₀ ≤ K) (S : Finset K₀.G) : Finset K.G :=
  Finset.univ.filter (fun g => res h g ∈ S)

@[simp] lemma mem_lifts {h : K₀ ≤ K} {S : Finset K₀.G} {g : K.G} :
    g ∈ lifts h S ↔ res h g ∈ S := by simp [lifts]

variable (h : K₀ ≤ K) (S : Finset K₀.G)

lemma coe_lifts : (lifts h S : Set K.G) = res h ⁻¹' (S : Set K₀.G) :=
  Set.ext fun _ => mem_lifts

@[simp] lemma lifts_nonempty : (lifts h S).Nonempty ↔ S.Nonempty := by
  refine ⟨fun ⟨_, hg⟩ => ⟨_, mem_lifts.mp hg⟩, ?_⟩
  rintro ⟨g, hg⟩
  obtain ⟨g, rfl⟩ := surjective_res h g
  exact ⟨g, mem_lifts.mpr hg⟩

lemma card_lifts :
    (lifts h S).card * K₀.d = S.card * K.d := by
  rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq, coe_lifts,
    ← K₀.card_G, MonoidHom.card_preimage_mul (surjective_res h),
    Nat.card_coe_set_eq, Set.ncard_coe_finset, card_G]

lemma card_fiber_res (g : K₀.G) :
    Nat.card {g' // res h g' = g} * K₀.d = K.d := by
  rw [← K₀.card_G, MonoidHom.card_fiber_mul (surjective_res h), card_G]

@[simp] lemma lifts_refl (h₀ : K₀ ≤ K₀) : lifts h₀ S = S := by ext; simp

@[simp] lemma lifts_lifts (h₀ : K₀ ≤ K₁) (h₁ : K₁ ≤ K) :
    lifts h₁ (lifts h₀ S) = lifts (h₀.trans h₁) S := by ext; simp

end OAI.NumberTheory.Langlands.GField

namespace OAI.NumberTheory.Langlands.Finset
open _root_.Finset

variable {G : Type*} [Group G]

/-- Multiply a finset of group elements on the left. Like pointwise scalar action,
but avoids a decidable equality argument. -/
@[expose] def leftMul (g : G) (S : Finset G) : Finset G :=
  S.map (Equiv.mulLeft g).toEmbedding

lemma mem_leftMul {g x : G} {S : Finset G} :
    x ∈ S.leftMul g ↔ ∃ y ∈ S, g * y = x := mem_map

lemma mem_leftMul' {g x : G} {S : Finset G} :
    x ∈ S.leftMul g ↔ g⁻¹ * x ∈ S := by simp [mem_leftMul, ← eq_inv_mul_iff_mul_eq]

@[simp] lemma mul_mem_leftMul {g x : G} {S : Finset G} :
    g * x ∈ S.leftMul g ↔ x ∈ S := by simp [mem_leftMul']

variable (g h : G) (S : Finset G)

@[simp] lemma card_leftMul : (S.leftMul g).card = S.card := card_map _

@[simp] lemma leftMul_nonempty : (S.leftMul g).Nonempty ↔ S.Nonempty :=
  map_nonempty

lemma leftMul_mono : Monotone (leftMul g) := by
  intro S T h x
  simp only [mem_leftMul']
  exact fun hx => h hx

@[simp] lemma leftMul_one : S.leftMul 1 = S := by ext; simp [mem_leftMul']

lemma leftMul_mul : S.leftMul (g * h) = (S.leftMul h).leftMul g := by
  ext; simp [mem_leftMul', mul_assoc]

/-- Bijection with translate. -/
@[expose] def equivLeftMul : S ≃ S.leftMul g :=
  (Equiv.mulLeft g).subtypeEquiv fun _ => mul_mem_leftMul.symm

@[simp] lemma equivLeftMul_apply (x) : (S.equivLeftMul g x).val = g * x := rfl

@[simp] lemma equivLeftMul_symm_apply (x) : ((S.equivLeftMul g).symm x).val = g⁻¹ * x := rfl

lemma sum_leftMul {M : Type*} [AddCommMonoid M] (f : G → M) :
    ∑ x ∈ S.leftMul g, f x = ∑ x ∈ S, f (g * x) := sum_map ..

end OAI.NumberTheory.Langlands.Finset

lemma OAI.NumberTheory.Langlands.GField.leftMul_lifts {K₀ K : GField} (h : K₀ ≤ K) (S : Finset K₀.G) (g : K.G) :
    (lifts h S).leftMul g = lifts h (S.leftMul (res h g)) := by
  ext; simp [Finset.mem_leftMul']
