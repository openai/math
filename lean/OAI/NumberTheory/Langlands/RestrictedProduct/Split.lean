module

public import OAI.NumberTheory.Langlands.RestrictedProduct.Topology
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Split restricted products by partitioning the index set
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace OAI.NumberTheory.Langlands.RestrictedProduct
open _root_.RestrictedProduct

variable {ι : Type*} {R : ι → Type*} [∀ i, TopologicalSpace (R i)]

section

variable {A : ∀ i, Set (R i)}

local notation "P" => Πʳ i, [R i, A i]

/-- Restriction along an injection. -/
def pull {κ : Type*} (j : κ → ι) (hj : Function.Injective j) (x : P) :
    Πʳ k, [R (j k), A (j k)] :=
  ⟨fun k => x (j k), hj.tendsto_cofinite.eventually x.eventually⟩

theorem continuous_pull {κ : Type*} (j : κ → ι) (hj : Function.Injective j) :
    Continuous (pull (A := A) j hj) :=
  mapAlong_continuous R _ j hj.tendsto_cofinite (fun _ => id)
    (Eventually.of_forall (fun _ => mapsTo_id _)) (fun _ => continuous_id)

section

variable {α β : Type*} (e : α ⊕ β ≃ ι)

local notation "l" a:arg => e (Sum.inl a)
local notation "r" b:arg => e (Sum.inr b)

theorem eventually_sum {p : ι → Prop}
    (ha : ∀ᶠ a in cofinite, p (l a)) (hb : ∀ᶠ b in cofinite, p (r b)) :
    ∀ᶠ i in cofinite, p i := by
  rw [eventually_cofinite] at *
  apply ((ha.image (fun a => l a)).union (hb.image (fun b => r b))).subset
  intro i hi
  obtain ⟨a|b, rfl⟩ := e.surjective i
  · exact Or.inl ⟨a, hi, rfl⟩
  · exact Or.inr ⟨b, hi, rfl⟩

local notation "Q" => Πʳ a, [R (l a), A (l a)] × Πʳ b, [R (r b), A (r b)]

/-- Split along a sum decomposition of the index set. -/
def splitSum (hA : ∀ i, IsOpen (A i)) : P ≃ₜ Q := by
  have hl : Function.Injective (fun a => l a) := e.injective.comp Sum.inl_injective
  have hr : Function.Injective (fun b => r b) := e.injective.comp Sum.inr_injective
  let f (x : P) : Q := (pull _ hl x, pull _ hr x)
  have inj : Function.Injective f := by
    intro x y h
    refine DFunLike.ext _ _ fun i => ?_
    obtain ⟨a|b, rfl⟩ := e.surjective i
    · exact congrArg (fun z => z.1 a) h
    · exact congrArg (fun z => z.2 b) h
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨x, h⟩ := ((Equiv.piCongrLeft R e).symm.trans
      (Equiv.sumPiEquivProdPi _)).surjective (y.1, y.2)
    have hl' : (fun a => x (l a)) = y.1 := congrArg Prod.fst h
    have hr' : (fun b => x (r b)) = y.2 := congrArg Prod.snd h
    refine ⟨⟨x, eventually_sum e ?_ ?_⟩, Prod.ext
      (DFunLike.coe_injective hl') (DFunLike.coe_injective hr')⟩
    · exact y.1.eventually.mono (fun a ha => (congrFun hl' a).symm ▸ ha)
    · exact y.2.eventually.mono (fun b hb => (congrFun hr' b).symm ▸ hb)
  refine (Equiv.ofBijective f ⟨inj, sur⟩).toHomeomorphOfContinuousOpen
    ((continuous_pull _ hl).prodMk (continuous_pull _ hr)) ?_
  intro U hU
  change IsOpen (f '' U)

  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨V, hV, hxV, he, sub⟩ := exists_box hA (hU.mem_nhds hx)
  have h1 := isOpen_box (fun a => hA (l a)) (fun a => hV (l a)) (hl.tendsto_cofinite.eventually he)
  have h2 := isOpen_box (fun b => hA (r b)) (fun b => hV (r b)) (hr.tendsto_cofinite.eventually he)
  refine mem_of_superset ((h1.prod h2).mem_nhds ⟨fun _ => hxV _, fun _ => hxV _⟩) ?_
  intro y hy
  obtain ⟨z, rfl⟩ := sur y
  refine ⟨z, sub (fun i => ?_), rfl⟩
  obtain ⟨a|b, rfl⟩ := e.surjective i
  · exact hy.1 a
  · exact hy.2 b

variable (hA : ∀ i, IsOpen (A i))

@[simp] theorem splitSum_fst (x : P) (a) : (splitSum e hA x).1 a = x (l a) := rfl

@[simp] theorem splitSum_snd (x : P) (b) : (splitSum e hA x).2 b = x (r b) := rfl

@[simp] theorem splitSum_symm_left (x : Q) (a) : (splitSum e hA).symm x (l a) = x.1 a := by
  rw [← splitSum_fst e hA, Homeomorph.apply_symm_apply]

@[simp] theorem splitSum_symm_right (x : Q) (b) : (splitSum e hA).symm x (r b) = x.2 b := by
  rw [← splitSum_snd e hA, Homeomorph.apply_symm_apply]

end

local notation "Q" s:arg => Πʳ i : ↥s, [R i, A i]

section

variable (s : Set ι) (hA : ∀ i, IsOpen (A i))

open Classical in
/-- Split along a subset of the index set. -/
def split (s : Set ι) (hA : ∀ i, IsOpen (A i)) : P ≃ₜ Q s × Q (sᶜ) :=
  splitSum (Equiv.sumCompl (· ∈ s)) hA

@[simp] theorem split_fst (x : P) (i : s) : (split s hA x).1 i = x i := rfl

@[simp] theorem split_snd (x : P) (i : ↥(sᶜ)) : (split s hA x).2 i = x i := rfl

theorem split_symm_left (x : Q s × Q (sᶜ)) {i : ι} (hi : i ∈ s) :
    (split s hA).symm x i = x.1 ⟨i, hi⟩ :=
  congrArg (fun y => y.1 ⟨i, hi⟩) ((split s hA).apply_symm_apply x)

theorem split_symm_right (x : Q s × Q (sᶜ)) {i : ι} (hi : i ∉ s) :
    (split s hA).symm x i = x.2 ⟨i, hi⟩ :=
  congrArg (fun y => y.2 ⟨i, hi⟩) ((split s hA).apply_symm_apply x)

end

/-- Finite restricted product is an ordinary product. -/
def finiteHomeo [Finite ι] : P ≃ₜ (∀ i, R i) where
  toFun x := x
  invFun x := ⟨x, by simp⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_coe
  continuous_invFun := continuous_iff_continuousAt.mpr fun x =>
    tendsto (fun i => (continuous_apply i).tendsto x) (by simp)

local notation "D" i:arg => Πʳ j : {j // j ≠ i}, [R j, A j]

/-- Split off a single factor. -/
def splitAt (i : ι) (hA : ∀ i, IsOpen (A i)) : P ≃ₜ R i × D i :=
  (split {i} hA).trans ((finiteHomeo.trans (Homeomorph.piUnique _)).prodCongr (.refl _))

variable (i : ι) (hA : ∀ i, IsOpen (A i))

@[simp] theorem splitAt_fst (x : P) : (splitAt i hA x).1 = x i := rfl

@[simp] theorem splitAt_snd (x : P) (j : {j // j ≠ i}) :
    (splitAt i hA x).2 j = x j := rfl

@[simp] theorem splitAt_symm_same (x : R i × D i) :
    (splitAt i hA).symm x i = x.1 :=
  congrArg Prod.fst ((splitAt i hA).apply_symm_apply x)

theorem splitAt_symm_of_ne (x : R i × D i) {j : ι} (hj : j ≠ i) :
    (splitAt i hA).symm x j = x.2 ⟨j, hj⟩ :=
  congrArg (fun y => y.2 ⟨j, hj⟩) ((splitAt i hA).apply_symm_apply x)

end

variable [∀ i, Mul (R i)] {S : ι → Type*} [∀ i, SetLike (S i) (R i)]
  [∀ i, MulMemClass (S i) (R i)] {A : ∀ i, S i}

local notation "P" => Πʳ i, [R i, A i]
local notation "Q" s:arg => Πʳ i : ↥s, [R i, A i]
local notation "D" i:arg => Πʳ j : {j // j ≠ i}, [R j, A j]

/-- Multiplicative splitting along a subset of the index set. -/
@[to_additive /-- Additive splitting along a subset of the index set. -/]
def splitMul (s : Set ι) (hA : ∀ i, IsOpen (A i : Set (R i))) :
    P ≃ₜ* Q s × Q (sᶜ) where
  __ := split s hA
  map_mul' _ _ := rfl

/-- Multiplicative splitting off a single factor. -/
@[to_additive /-- Additive splitting off a single factor. -/]
def splitAtMul (i : ι) (hA : ∀ i, IsOpen (A i : Set (R i))) :
    P ≃ₜ* R i × D i where
  __ := splitAt i hA
  map_mul' _ _ := rfl

@[to_additive (attr := simp)]
theorem splitMul_apply (s : Set ι) (hA : ∀ i, IsOpen (A i : Set (R i))) (x : P) :
    splitMul s hA x = split s hA x := rfl

@[to_additive (attr := simp)]
theorem splitAtMul_apply (i : ι) (hA : ∀ i, IsOpen (A i : Set (R i))) (x : P) :
    splitAtMul i hA x = splitAt i hA x := rfl

end OAI.NumberTheory.Langlands.RestrictedProduct
