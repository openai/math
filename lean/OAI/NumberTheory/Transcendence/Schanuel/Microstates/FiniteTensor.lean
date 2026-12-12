module

public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Tensor
import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.FiniteProduct

/-!
# Finite tensor products of tight states
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit Circuit.BundleLabels CAT StateSpace Filter
open scoped Topology unitInterval

variable {ι κ α β : Type} {p q r n : ℕ}

variable {S : α → Type} {Ω : Type}

namespace Microstates

def unpeel (i : α) (S : α → Type) :
    S i ⊕ (Σ j : {j // j ≠ i}, S j) ≃ Sigma S :=
  Equiv.ofBijective (Sum.elim (Sigma.mk i) fun j => ⟨j.1.1, j.2⟩) (by
    constructor
    · rintro (x|⟨⟨j,hj⟩,x⟩) (y|⟨⟨k,hk⟩,y⟩) h
      · cases h; rfl
      · exact (hk (congrArg Sigma.fst h).symm).elim
      · exact (hj (congrArg Sigma.fst h)).elim
      · cases h; rfl
    · rintro ⟨j,x⟩
      by_cases h : j = i
      · subst j; exact ⟨.inl x,rfl⟩
      · exact ⟨.inr ⟨⟨j,h⟩,x⟩,rfl⟩)

@[simp] lemma unpeel_inl (i : α) (x : S i) :
    unpeel i S (.inl x) = ⟨i,x⟩ := rfl

@[simp] lemma unpeel_inr (i : α) (y : Σ j : {j // j ≠ i}, S j) :
    unpeel i S (.inr y) = ⟨y.1.1, y.2⟩ := rfl

end Microstates

namespace StateSpace
variable {A : StateSpace}

def digitTensorFamily [Finite α] (x : ∀ i, A (ComplexDigits n (S i))) : A (ComplexDigits n (Sigma S)) :=
  run (ComplexDigits.sigma n S).toEquiv.symm (packPi x)

lemma label_digitTensorFamily [Fintype α] (s : Ω → ComplexDigits n (Sigma S)) (x : ∀ i, A (ComplexDigits n (S i))) :
    label s (digitTensorFamily x) = ∏ i, label (fun a j => s a ⟨i,j⟩) (x i) := by
  rw [digitTensorFamily, label_run, label_packPi]
  rfl

lemma digitTensorFamily_splitAt [Finite α] (x : ∀ i, A (ComplexDigits n (S i))) (i : α) :
    digitTensorFamily x = busReindex (Microstates.unpeel i S) (busTensor (x i)
      (digitTensorFamily (fun j : {j // j ≠ i} => x j))) := by
  classical
  let := Fintype.ofFinite α
  apply label_injective
  rw [label_digitTensorFamily, label_busReindex, label_busTensor, label_digitTensorFamily,
    Fintype.prod_eq_mul_prod_subtype_ne _ i]
  rfl

lemma sq_digitTensorFamily [Fintype α] (x y : ∀ i, A (ComplexDigits n (S i))) :
    dist (digitTensorFamily x) (digitTensorFamily y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  rw [digitTensorFamily, digitTensorFamily, dist_run, sq_packPi]

end StateSpace

namespace Microstates

variable (d : Microstates)

section Empty
variable [Finite ι] [IsEmpty ι]

instance : Subsingleton (d.Pad ι) where
  allEq x y := x.realizes.unique (Subsingleton.elim y.rep x.rep ▸ y.realizes)

lemma address_empty (s : ι → Ω) (x : d.Pad ι) : d.address s x = 1 := by
  rw [address, limitLabel, ← map_one (cut ..)]
  congr 1
  funext n
  exact label_eq.mpr ⟨Equiv.ofUnique _ Unit, fun _ => rfl, Subsingleton.elim ..⟩

lemma fine_empty [Facts] (f : d.Series ι) : d.Fine f where
  near := Subsingleton.elim f (d.step ι) ▸ UL.Near.refl _
  caps := .of_forall (fun n => by
    rw [Subsingleton.elim (f n) (d.cold _)]
    exact caps_anchor _ le_rfl d.ok)
  tight := {
    low := fun _ => tendsto_const_nhds.congr (fun _ => (dist_eq_zero.mpr (Subsingleton.elim ..)).symm)
    high := fun _ => tendsto_const_nhds.congr (fun _ => (dist_eq_zero.mpr (Subsingleton.elim ..)).symm)
  }

end Empty

variable [∀ i, Finite (S i)]

lemma grow_tensorFamily [fi : Finite α] (x : ∀ i, d.A (Board r (S i))) (n : ℕ) :
    d.grow (digitTensorFamily x) n = digitTensorFamily (fun i => d.grow (x i) n) := by
  induction α, fi using nary_induction_fin with
  | empty => exact Subsingleton.elim ..
  | peel α i ih =>
    conv_rhs => rw [digitTensorFamily_splitAt _ i]
    rw [digitTensorFamily_splitAt x i, grow_reindex, grow_tensor, ih]

variable {d} [Facts]

lemma Fine.tensorFamily [fi : Finite α] {f : ∀ i, d.Series (S i)} (h : ∀ i, d.Fine (f i)) :
    d.Fine (fun n => digitTensorFamily (fun i => f i n)) := by
  induction α, fi using nary_induction_fin with
  | empty => exact d.fine_empty _
  | peel α i ih =>
    conv => enter [2, n]; rw [digitTensorFamily_splitAt _ i]
    exact ((h i).tensor (ih (fun j => h j))).reindex _

variable (d)

/-- Finite tensor of pad states. -/
def tensorFamily [Finite α] (x : ∀ i, d.Pad (S i)) : d.Pad (Sigma S) :=
  (Fine.tensorFamily (fun i => (x i).fine)).pad

variable {d} in
lemma Realizes.tensorFamily [Finite α] {f : ∀ i, d.Series (S i)} {x : ∀ i, d.Pad (S i)}
    (h : ∀ i, Realizes (f i) (x i)) :
    Realizes (fun n => digitTensorFamily (fun i => f i n)) (d.tensorFamily x) := by
  apply (Fine.tensorFamily (fun i => (x i).fine)).realizes.congr_dist
  let := Fintype.ofFinite α
  simpa [← sq_digitTensorFamily, Real.sqrt_sq dist_nonneg] using
    (tendsto_finsetSum Finset.univ (fun i _ => (((x i).realizes.eq_iff (h i)).mp rfl).pow 2)).sqrt

lemma sq_tensorFamily [Fintype α] (x y : ∀ i, d.Pad (S i)) :
    dist (d.tensorFamily x) (d.tensorFamily y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 :=
  tendsto_nhds_unique
    (((Realizes.tensorFamily (fun i => (x i).realizes)).dist
      (Realizes.tensorFamily (fun i => (y i).realizes))).pow 2)
    ((tendsto_finsetSum _ (fun i _ => ((x i).realizes.dist (y i).realizes).pow 2)).congr
      (fun _ => (sq_digitTensorFamily ..).symm))

lemma sq_embed_tensorFamily [Fintype α] (x : ∀ i, d.A (Board r (S i))) (y : ∀ i, d.Pad (S i)) :
    dist (d.embed (digitTensorFamily x)) (d.tensorFamily y).val ^ 2 =
      ∑ i, dist (d.embed (x i)) (y i).val ^ 2 :=
  tendsto_nhds_unique
    (((d.lim_embed _).dist (Realizes.tensorFamily (fun i => (y i).realizes))).pow 2)
    ((tendsto_finsetSum _ (fun i _ => ((d.lim_embed (x i)).dist (y i).realizes).pow 2)).congr
      (fun _ => by rw [grow_tensorFamily, sq_digitTensorFamily]))

@[simp] lemma address_tensorFamily [Fintype α] (s : Sigma S → Ω) (x : ∀ i, d.Pad (S i)) :
    d.address s (d.tensorFamily x) = ∏ i, d.address (fun j => s ⟨i,j⟩) (x i) := by
  rw [(Realizes.tensorFamily (fun i => (x i).realizes)).address]
  simp only [limitLabel, address, label_digitTensorFamily, ← map_prod]
  congr 1
  funext n
  rw [Finset.prod_apply]

lemma tensorFamily_splitAt [Finite α] (x : ∀ i, d.Pad (S i)) (i : α) :
    d.tensorFamily x = d.reindex (unpeel i S)
      (d.tensor (x i) (d.tensorFamily (fun j : {j // j ≠ i} => x j))) := by
  classical
  let := Fintype.ofFinite α
  apply d.address_injective
  simp
  exact Fintype.prod_eq_mul_prod_subtype_ne _ i

end Microstates

namespace StateSpace

variable {A : StateSpace}

/-- Assemble finite states on a product. -/
def digitTensorRows [Finite α] (x : α → A (ComplexDigits n ι)) : A (ComplexDigits n (α × ι)) :=
  run (ComplexDigits.curry n α ι).toEquiv.symm (packPi x)

lemma digitTensorRows_eq [Finite α] (x : α → A (ComplexDigits n ι)) :
    digitTensorRows x = busReindex (Equiv.sigmaEquivProd α ι)
      (digitTensorFamily x) := by
  apply label_injective
  rw [digitTensorRows, label_busReindex, digitTensorFamily, label_run, label_run]
  rfl

end StateSpace

namespace Microstates

variable (d : Microstates) [Finite ι]

lemma grow_tensorRows [Finite α] (x : α → d.A (Board r ι)) (n : ℕ) :
    d.grow (digitTensorRows x) n = digitTensorRows (fun i => d.grow (x i) n) := by
  rw [digitTensorRows_eq, grow_reindex, grow_tensorFamily, ← digitTensorRows_eq]

variable [Facts]

/-- Assemble pad states on a product. -/
def tensorRows [Finite α] (x : α → d.Pad ι) : d.Pad (α × ι) :=
  d.reindex (Equiv.sigmaEquivProd α ι) (d.tensorFamily x)

variable {d}

lemma Realizes.tensorRows [Finite α] {f : α → d.Series ι} {x : α → d.Pad ι}
    (h : ∀ i, Realizes (f i) (x i)) :
    Realizes (fun n => digitTensorRows (fun i => f i n)) (d.tensorRows x) := by
  simp_rw [digitTensorRows_eq]
  exact (Realizes.tensorFamily h).reindex _

lemma Fine.tensorRows [Finite α] {f : α → d.Series ι} (h : ∀ i, d.Fine (f i)) :
    d.Fine (fun n => digitTensorRows (fun i => f i n)) := by
  simp_rw [digitTensorRows_eq]
  exact (Fine.tensorFamily h).reindex _

variable (d) [Fintype α]

lemma sq_tensorRows (x y : α → d.Pad ι) :
    dist (d.tensorRows x) (d.tensorRows y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  rw [tensorRows, tensorRows, dist_reindex, sq_tensorFamily]

lemma sq_embed_tensorRows (x : α → d.A (Board r ι)) (y : α → d.Pad ι) :
    dist (d.embed (digitTensorRows x)) (d.tensorRows y).val ^ 2 =
      ∑ i, dist (d.embed (x i)) (y i).val ^ 2 := by
  rw [digitTensorRows_eq, tensorRows, dist_embed_reindex, sq_embed_tensorFamily]

@[simp] lemma address_tensorRows (s : α × ι → Ω) (x : α → d.Pad ι) :
    d.address s (d.tensorRows x) = ∏ i, d.address (fun j => s (i,j)) (x i) := by
  rw [tensorRows, address_reindex, address_tensorFamily]
  rfl

end Microstates

namespace StateSpace

variable {A : StateSpace}

/-- Assemble finite single-wire states. -/
def digitTensorScalars [Finite α] (x : α → A (ComplexDigits n Unit)) : A (ComplexDigits n α) :=
  run (ComplexDigits.singles n α).toEquiv.symm (packPi x)

lemma digitTensorScalars_eq [Finite α] (x : α → A (ComplexDigits n Unit)) :
    digitTensorScalars x = busReindex ((Equiv.sigmaEquivProd α Unit).trans (Equiv.prodPUnit α))
      (digitTensorFamily x) := by
  apply label_injective
  rw [digitTensorScalars, label_busReindex, digitTensorFamily, label_run, label_run]
  rfl

end StateSpace

namespace Microstates

variable (d : Microstates)

lemma grow_tensorScalars [Finite α] (x : α → d.A (Board r Unit)) (n : ℕ) :
    d.grow (digitTensorScalars x) n = digitTensorScalars (fun i => d.grow (x i) n) := by
  rw [digitTensorScalars_eq, grow_reindex, grow_tensorFamily, ← digitTensorScalars_eq]

variable [Facts]

/-- Assemble pad single-wire states. -/
def tensorScalars [Finite α] (x : α → d.Pad Unit) : d.Pad α :=
  d.reindex ((Equiv.sigmaEquivProd α Unit).trans (Equiv.prodPUnit α)) (d.tensorFamily x)

variable {d}

lemma Realizes.tensorScalars [Finite α] {f : α → d.Series Unit} {x : α → d.Pad Unit}
    (h : ∀ i, Realizes (f i) (x i)) :
    Realizes (fun n => digitTensorScalars (fun i => f i n)) (d.tensorScalars x) := by
  simp_rw [digitTensorScalars_eq]
  exact (Realizes.tensorFamily h).reindex _

lemma Fine.tensorScalars [Finite α] {f : α → d.Series Unit} (h : ∀ i, d.Fine (f i)) :
    d.Fine (fun n => digitTensorScalars (fun i => f i n)) := by
  simp_rw [digitTensorScalars_eq]
  exact (Fine.tensorFamily h).reindex _

variable (d) [Fintype α]

lemma sq_tensorScalars (x y : α → d.Pad Unit) :
    dist (d.tensorScalars x) (d.tensorScalars y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  rw [tensorScalars, tensorScalars, dist_reindex, sq_tensorFamily]

lemma sq_embed_tensorScalars (x : α → d.A (Board r Unit)) (y : α → d.Pad Unit) :
    dist (d.embed (digitTensorScalars x)) (d.tensorScalars y).val ^ 2 =
      ∑ i, dist (d.embed (x i)) (y i).val ^ 2 := by
  rw [digitTensorScalars_eq, tensorScalars, dist_embed_reindex, sq_embed_tensorFamily]

@[simp] lemma address_tensorScalars (s : α → Ω) (x : α → d.Pad Unit) :
    d.address s (d.tensorScalars x) = ∏ i, d.address (fun _ => s i) (x i) := by
  rw [tensorScalars, address_reindex, address_tensorFamily]
  rfl

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel
