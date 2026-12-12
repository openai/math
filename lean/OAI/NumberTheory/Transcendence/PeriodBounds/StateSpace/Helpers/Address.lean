/- Adapted from the address section of OAI.NumberTheory.Transcendence.Schanuel.Pad.Tensor. -/
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Tensor
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Action

/-!
# Address pad tensors

For coherence (assembly as side hypotheses e.g. `[StateSpace.TensorFacts]`):
`apply StateSpace.address_injective`, then simplify `StateSpace.address` of
tensors/piles/reindex. Goal reduces to ordinary commutative monoid arithmetic.
Use local simp attributes; see lemmas below. Also for complex operations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit

variable [Digit] {A : Arena} {t : Therm} {Ω ι κ : Type}
variable [Finite ι]

abbrev LabelSequence (A : Arena) (Ω : Type) :=
  (n : ℕ) → BundleLabels.Label A (box Ω n)

def address (s : ι → Ω) (x : StateSpace A t ι) : LabelSequence A Ω :=
  fun n => BundleLabels.label (fun ω i => ω (s i)) (x.rho n)

variable [TensorFacts] [A.FlagInterpolation] [A.Fold]

lemma address_injective : Function.Injective (address (fun i => i) : StateSpace A t ι → _) :=
  fun _ _ h => ext_rho fun n => BundleLabels.label_injective (congrFun h n)

lemma address_pile [Fintype κ] (s : κ × ι → Ω) (x : κ → StateSpace A t ι) :
    address s (pile x) = ∏ i, address (fun j => s (i,j)) (x i) := by
  funext n
  erw [Finset.prod_apply, address, rho_pile, DigitBand.pile, BundleLabels.label_run, label_packPi]
  rfl

lemma address_power [Fintype κ] (s : κ × ι → Ω) (x : StateSpace A t ι) :
    address s (power κ x) = ∏ i, address (fun j => s (i,j)) x :=
  address_pile ..

lemma address_tensor [Finite κ] (s : ι ⊕ κ → Ω) (x : StateSpace A t ι) (y : StateSpace A t κ) :
    address s (tensor x y) =
      address (fun i => s (.inl i)) x * address (fun i => s (.inr i)) y := by
  funext n
  erw [address, rho_tensor, DigitBand.stitch, BundleLabels.label_run, BundleLabels.label_pack]
  rfl

lemma address_reindex [Finite κ] (s : κ → Ω) (e : ι ≃ κ) (x : StateSpace A t ι) :
    address s (x.reindex e) = address (fun i => s (e i)) x := by
  funext n
  erw [address, rho_reindex, BundleLabels.label_run]
  rfl

lemma address_empty [IsEmpty ι] (s : ι → Ω) (x : StateSpace A t ι) : address s x = 1 := by
  let e := Equiv.equivOfIsEmpty (Empty × ι) ι
  rw [thin.allEq x ((x.power Empty).reindex e), address_reindex, address_power]
  simp

lemma address_cpile [Fintype κ] (s : ((κ × ι) × Bool) → Ω) (x : κ → ComplexState A t ι) :
    address s (cpile x) = ∏ i, address (fun p => s ((i,p.1), p.2)) (x i) := by
  rw [cpile, address_reindex, address_pile]
  rfl

lemma address_cpower [Fintype κ] (s : ((κ × ι) × Bool) → Ω) (x : ComplexState A t ι) :
    address s (cpower κ x) = ∏ i, address (fun p => s ((i,p.1), p.2)) x :=
  address_cpile ..

lemma address_creindex [Finite κ] (s : κ × Bool → Ω) (e : ι ≃ κ) (x : ComplexState A t ι) :
    address s (x.creindex e) = address (fun p => s (e p.1, p.2)) x := by
  rw [creindex, address_reindex]
  rfl

lemma address_ctensor [Finite κ] (s : (ι ⊕ κ) × Bool → Ω)
    (x : ComplexState A t ι) (y : ComplexState A t κ) :
    address s (ctensor x y) =
      address (fun p => s (.inl p.1, p.2)) x *
      address (fun p => s (.inr p.1, p.2)) y := by
  rw [ctensor, address_reindex, address_tensor]
  rfl

variable [Finite κ] {ν μ : Type} [Finite ν] [Finite μ]

attribute [local simp] address_tensor address_reindex address_ctensor address_creindex

lemma reindex_refl (x : StateSpace A t ι) : x.reindex (Equiv.refl _) = x := by
  apply address_injective
  simp

lemma reindex_reindex (f : κ ≃ ν) (e : ι ≃ κ) (x : StateSpace A t ι) :
    (x.reindex e).reindex f = x.reindex (e.trans f) := by
  apply address_injective
  simp

lemma reindex_symm (e : ι ≃ κ) (x : StateSpace A t ι) :
    (x.reindex e).reindex e.symm = x := by
  simp [reindex_reindex, reindex_refl]

lemma reindex_symm' (e : ι ≃ κ) (x : StateSpace A t κ) :
    (x.reindex e.symm).reindex e = x := by
  simp [reindex_reindex, reindex_refl]

lemma reindex_eq_iff (e : ι ≃ κ) (x : StateSpace A t ι) (y : StateSpace A t κ) :
    x.reindex e = y ↔ x = y.reindex e.symm := by
  constructor <;> rintro rfl
  · exact (reindex_symm ..).symm
  · exact reindex_symm' ..

lemma reindex_tensor (e : ι ≃ ν) (f : κ ≃ μ) (x : StateSpace A t ι) (y : StateSpace A t κ) :
    (x.tensor y).reindex (e.sumCongr f) = (x.reindex e).tensor (y.reindex f) := by
  apply address_injective
  simp

lemma tensor_comm (x : StateSpace A t ι) (y : StateSpace A t κ) :
    (x.tensor y).reindex (Equiv.sumComm ..) = y.tensor x := by
  apply address_injective
  simp [mul_comm]

lemma tensor_assoc (x : StateSpace A t ι) (y : StateSpace A t κ) (z : StateSpace A t ν) :
    ((x.tensor y).tensor z).reindex (Equiv.sumAssoc ..) = x.tensor (y.tensor z) := by
  apply address_injective
  simp [mul_assoc]

lemma pile_sum (x : κ ⊕ ν → StateSpace A t ι) :
    (pile x).reindex (Equiv.sumProdDistrib ..) =
      tensor (pile fun i => x (.inl i)) (pile fun i => x (.inr i)) := by
  let := Fintype.ofFinite κ
  let := Fintype.ofFinite ν
  apply address_injective
  simp [address_pile, Fintype.prod_sum_type]

lemma pile_tensor (x : ν → StateSpace A t ι) (y : ν → StateSpace A t κ) :
    (pile fun i => (x i).tensor (y i)).reindex (Equiv.prodSumDistrib ..) =
      (pile x).tensor (pile y) := by
  let := Fintype.ofFinite ν
  apply address_injective
  simp [address_pile, Finset.prod_mul_distrib]

lemma pile_reindex (e : ι ≃ κ) (x : ν → StateSpace A t ι) :
    (pile fun i => (x i).reindex e) = (pile x).reindex ((Equiv.refl _).prodCongr e) := by
  let := Fintype.ofFinite ν
  apply address_injective
  simp [address_pile]

lemma pile_relabel (e : κ ≃ ν) (x : ν → StateSpace A t ι) :
    (pile fun i => x (e i)).reindex (e.prodCongr (Equiv.refl _)) = pile x := by
  let := Fintype.ofFinite ν
  let := Fintype.ofFinite κ
  apply address_injective
  rw [address_reindex, address_pile, address_pile, ← e.prod_comp]
  rfl

lemma pile_unit (x : Unit → StateSpace A t ι) :
    (pile x).reindex (Equiv.punitProd _) = x () := by
  apply address_injective
  simp [address_pile]

lemma pile_pair (x : Bool → StateSpace A t ι) (e : Bool × ι ≃ (ι ⊕ ι))
    (h : ∀ i, e (false,i) = .inl i) (h' : ∀ i, e (true,i) = .inr i) :
    (pile x).reindex e = (x false).tensor (x true) := by
  apply address_injective
  simp [address_pile, h, h', mul_comm]

lemma creindex_refl (x : ComplexState A t ι) : x.creindex (Equiv.refl _) = x := by
  apply address_injective
  simp

lemma creindex_creindex (f : κ ≃ ν) (e : ι ≃ κ) (x : ComplexState A t ι) :
    (x.creindex e).creindex f = x.creindex (e.trans f) := by
  apply address_injective
  simp

lemma creindex_symm (e : ι ≃ κ) (x : ComplexState A t ι) :
    (x.creindex e).creindex e.symm = x := by
  simp [creindex_creindex, creindex_refl]

lemma creindex_symm' (e : ι ≃ κ) (x : ComplexState A t κ) :
    (x.creindex e.symm).creindex e = x := by
  simp [creindex_creindex, creindex_refl]

lemma creindex_eq_iff (e : ι ≃ κ) (x : ComplexState A t ι) (y : ComplexState A t κ) :
    x.creindex e = y ↔ x = y.creindex e.symm := by
  constructor <;> rintro rfl
  · exact (creindex_symm ..).symm
  · exact creindex_symm' ..

lemma creindex_ctensor (e : ι ≃ ν) (f : κ ≃ μ) (x : ComplexState A t ι) (y : ComplexState A t κ) :
    (x.ctensor y).creindex (e.sumCongr f) = (x.creindex e).ctensor (y.creindex f) := by
  apply address_injective
  simp

lemma ctensor_comm (x : ComplexState A t ι) (y : ComplexState A t κ) :
    (x.ctensor y).creindex (Equiv.sumComm ..) = y.ctensor x := by
  apply address_injective
  simp [mul_comm]

lemma ctensor_assoc (x : ComplexState A t ι) (y : ComplexState A t κ) (z : ComplexState A t ν) :
    ((x.ctensor y).ctensor z).creindex (Equiv.sumAssoc ..) = x.ctensor (y.ctensor z) := by
  apply address_injective
  simp [mul_assoc]

lemma cpile_sum (x : κ ⊕ ν → ComplexState A t ι) :
    (cpile x).creindex (Equiv.sumProdDistrib ..) =
      ctensor (cpile fun i => x (.inl i)) (cpile fun i => x (.inr i)) := by
  let := Fintype.ofFinite κ
  let := Fintype.ofFinite ν
  apply address_injective
  simp [address_cpile, Fintype.prod_sum_type]

lemma cpile_ctensor (x : ν → ComplexState A t ι) (y : ν → ComplexState A t κ) :
    (cpile fun i => (x i).ctensor (y i)).creindex (Equiv.prodSumDistrib ..) =
      (cpile x).ctensor (cpile y) := by
  let := Fintype.ofFinite ν
  apply address_injective
  simp [address_cpile, Finset.prod_mul_distrib]

lemma cpile_creindex (e : ι ≃ κ) (x : ν → ComplexState A t ι) :
    (cpile fun i => (x i).creindex e) = (cpile x).creindex ((Equiv.refl _).prodCongr e) := by
  let := Fintype.ofFinite ν
  apply address_injective
  simp [address_cpile]

lemma cpile_relabel (e : κ ≃ ν) (x : ν → ComplexState A t ι) :
    (cpile fun i => x (e i)).creindex (e.prodCongr (Equiv.refl _)) = cpile x := by
  let := Fintype.ofFinite ν
  let := Fintype.ofFinite κ
  apply address_injective
  rw [address_creindex, address_cpile, address_cpile, ← e.prod_comp]
  rfl

lemma cpile_unit (x : Unit → ComplexState A t ι) :
    (cpile x).creindex (Equiv.punitProd _) = x () := by
  apply address_injective
  simp [address_cpile]

lemma cpile_pair (x : Bool → ComplexState A t ι) (e : Bool × ι ≃ (ι ⊕ ι))
    (h : ∀ i, e (false,i) = .inl i) (h' : ∀ i, e (true,i) = .inr i) :
    (cpile x).creindex e = (x false).ctensor (x true) := by
  apply address_injective
  simp [address_cpile, h, h', mul_comm]

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
