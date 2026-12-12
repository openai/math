module

public import OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps.Discrete
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Stable operations: algebra and matrices -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps

open Filter

variable {α β γ : Type*} [Rel α] [Rel β] [Rel γ] {L : Lens}

lemma Sync.map₂ {x : Option ℕ → α} {y : Option ℕ → β}
    (hx : Sync L x) (hy : Sync L y) (f : α → β → γ) [Stable f] :
    Sync L (fun i => f (x i) (y i)) :=
  (hx.map f).ap hy

lemma Sync.constancy [Discrete α] {x : Option ℕ → α} (hx : Sync L x)
    {f : Option ℕ → α → β} (h : Sync L (fun i => f i (x none))) :
    Sync L (fun i => f i (x i)) :=
  h.congr (hx.flat.mono fun _ e => congrArg _ e.symm)

/-! ## Generic operations -/

instance [AddMonoidWithOne α] [Stable (0 : α)] [Stable (1 : α)]
    [Stable (@HAdd.hAdd α α α _)] : Stable (@Nat.cast α _) := by
  refine ⟨fun M => sync_pi fun n => ?_⟩
  change Sync M (fun _ => (n : α))
  induction n with
  | zero => simp only [Nat.cast_zero]; ac_sync
  | succ n ih => simp only [Nat.cast_succ]; ac_sync

instance [AddGroupWithOne α] [Stable (@Nat.cast α _)] [Stable (@Neg.neg α _)] :
    Stable (@Int.cast α _) := by
  refine ⟨fun M => sync_pi fun n => ?_⟩
  change Sync M (fun _ => (n : α))
  cases n with
  | ofNat n =>
    change Sync M (fun _ => ((n : ℤ) : α))
    simp only [Int.cast_natCast]; ac_sync
  | negSucc n =>
    simp only [Int.cast_negSucc]; ac_sync

instance [SubNegMonoid α] [Stable (@HAdd.hAdd α α α _)] [Stable (@Neg.neg α _)] :
    Stable (@HSub.hSub α α α _) := by
  rw [show (@HSub.hSub α α α _) = fun x y => x + -y from funext fun _ => funext fun _ =>
    sub_eq_add_neg ..]
  ac_sync

instance [DivInvMonoid α] [Stable (@HMul.hMul α α α _)] [Stable (@Inv.inv α _)] :
    Stable (@HDiv.hDiv α α α _) := by
  rw [show (@HDiv.hDiv α α α _) = fun x y => x * y⁻¹ from funext fun _ => funext fun _ =>
    div_eq_mul_inv ..]
  ac_sync

instance [Monoid α] [Stable (1 : α)] [Stable (@HMul.hMul α α α _)] :
    Stable (@HPow.hPow α ℕ α _) := by
  refine ⟨fun M x hx => sync_pi fun n => ?_⟩
  change Sync M (fun i => x i ^ n)
  induction n with
  | zero => simp only [pow_zero]; ac_sync
  | succ n ih => simp only [pow_succ]; ac_sync

instance [DivInvMonoid α] [Stable (@HPow.hPow α ℕ α _)] [Stable (@Inv.inv α _)] :
    Stable (@HPow.hPow α ℤ α _) := by
  refine ⟨fun M x hx => sync_pi fun n => ?_⟩
  change Sync M (fun i => x i ^ n)
  cases n with
  | ofNat n =>
    change Sync M (fun i => x i ^ (n : ℤ))
    simp only [zpow_natCast]; ac_sync
  | negSucc n =>
    simp only [zpow_negSucc]; ac_sync

instance [Discrete β] [AddCommMonoid α] [Stable (0 : α)] [Stable (@HAdd.hAdd α α α _)] :
    Stable (@Finset.sum β α _) := by
  classical
  refine ⟨fun M => sync_pi fun s f hf => ?_⟩
  change Sync M (fun i => ∑ b ∈ s, f i b)
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; ac_sync
  | insert _ _ h ih => simp only [Finset.sum_insert h]; ac_sync

instance [Discrete β] [CommMonoid α] [Stable (1 : α)] [Stable (@HMul.hMul α α α _)] :
    Stable (@Finset.prod β α _) := by
  classical
  refine ⟨fun M => sync_pi fun s f hf => ?_⟩
  change Sync M (fun i => ∏ b ∈ s, f i b)
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; ac_sync
  | insert _ _ h ih => simp only [Finset.prod_insert h]; ac_sync

instance (priority := low) [Mul α] [Stable (@HMul.hMul α α α _)] :
    Stable (@HSMul.hSMul α α α _) := stable (@HMul.hMul α α α _)

/-! ## ℂ -/

instance : Stable (0 : ℂ) := ⟨fun M => map_zero M.q⟩
instance : Stable (1 : ℂ) := ⟨fun M => map_one M.q⟩

instance : Stable (@HAdd.hAdd ℂ ℂ ℂ _) := ⟨fun M x hx y hy =>
  (map_add M.q x y).trans (congrArg₂ _ hx hy)⟩

instance : Stable (@HMul.hMul ℂ ℂ ℂ _) := ⟨fun M x hx y hy =>
  (map_mul M.q x y).trans (congrArg₂ _ hx hy)⟩

instance : Stable (@Neg.neg ℂ _) := ⟨fun M x hx =>
  (map_neg M.q x).trans (congrArg _ hx)⟩

instance : Stable (@Inv.inv ℂ _) := by
  classical
  refine ⟨fun M x hx => sync_graph (r := fun i y =>
    if x i = 0 then y = 0 else y * x i = 1) (by ac_sync) ?_⟩
  change ∀ i y, _ ↔ y = (x i)⁻¹
  intro i y
  by_cases h : x i = 0
  · simp [h]
  · rw [ite_eq_right h, ← one_div, eq_div_iff h]

instance : Stable (@Rat.cast ℂ _) := by
  rw [show (@Rat.cast ℂ _) = fun q => (q.num : ℂ) / q.den from funext Rat.cast_def]
  ac_sync

example : Stable (fun (x : ℂ) (n : ℕ) => ∑ i ∈ Finset.range n, (x - (i : ℂ))^(2 : ℕ) / (3 : ℂ)) := by
  ac_sync

/-! ## Pointwise operations, vectors -/

variable {m n l : Type*} [Rel m] [Rel n] [Rel l]

instance [Zero α] [Stable (0 : α)] :
    Stable (0 : n → α) :=
  ⟨fun M _ _ => constant (0 : α) M⟩

instance [One α] [Stable (1 : α)] :
    Stable (1 : n → α) :=
  ⟨fun M _ _ => constant (1 : α) M⟩

instance [Add α] [Stable (@HAdd.hAdd α α α _)] :
    Stable (@HAdd.hAdd (n → α) (n → α) (n → α) _) :=
  ⟨fun _ _ hx _ hy _ hi => (hx.ap hi).map₂ (hy.ap hi) (@HAdd.hAdd α α α _)⟩

instance [Neg α] [Stable (@Neg.neg α _)] :
    Stable (@Neg.neg (n → α) _) :=
  ⟨fun _ _ hx _ hi => (hx.ap hi).map (@Neg.neg α _)⟩

instance [Mul α] [Stable (@HMul.hMul α α α _)] :
    Stable (@HMul.hMul (n → α) (n → α) (n → α) _) :=
  ⟨fun _ _ hx _ hy _ hi => (hx.ap hi).map₂ (hy.ap hi) (@HMul.hMul α α α _)⟩

instance [SMul β α] [Stable (@HSMul.hSMul β α α _)] :
    Stable (@HSMul.hSMul β (n → α) (n → α) _) :=
  ⟨fun _ _ hx _ hy _ hi => hx.map₂ (hy.ap hi) (@HSMul.hSMul β α α _)⟩

instance [Rigid n] [DecidableEq n] [Zero α] [Stable (0 : α)] :
    Stable (@Pi.single n (fun _ => α) _ _) := by
  rw [show (@Pi.single n (fun _ => α) _ _) =
    fun i a j => if j = i then a else 0 by
      funext i a j; simp [Pi.single_apply]]
  ac_sync

instance [Discrete n] [Fintype n] [Mul α] [AddCommMonoid α] [Stable (0 : α)]
    [Stable (@HAdd.hAdd α α α _)] [Stable (@HMul.hMul α α α _)] :
    Stable (@dotProduct n α _ _ _) := by
  unfold dotProduct
  ac_sync

/-! ## Matrices -/

instance : Rel (Matrix m n α) := inferInstanceAs (Rel (m → n → α))

instance [Discrete m] [Discrete n] [Finite m] [Finite n] [Full α] :
    Full (Matrix m n α) := inferInstanceAs (Full (m → n → α))

instance [Full m] [Full n] [Rigid α] :
    Rigid (Matrix m n α) := inferInstanceAs (Rigid (m → n → α))

instance [Discrete m] [Discrete n] [Finite m] [Finite n] [Discrete α] :
    Discrete (Matrix m n α) := inferInstanceAs (Discrete (m → n → α))

instance : Stable ((@Matrix.of m n α) : (m → n → α) → _) := ⟨fun _ _ h => h⟩

instance [Zero α] [Stable (0 : α)] :
    Stable (0 : Matrix m n α) :=
  stable (0 : m → n → α)

instance [Add α] [Stable (@HAdd.hAdd α α α _)] :
    Stable (@HAdd.hAdd (Matrix m n α) (Matrix m n α) (Matrix m n α) _) :=
  stable (@HAdd.hAdd (m → n → α) (m → n → α) (m → n → α) _)

instance [Neg α] [Stable (@Neg.neg α _)] :
    Stable (@Neg.neg (Matrix m n α) _) :=
  stable (@Neg.neg (m → n → α) _)

instance [SMul β α] [Stable (@HSMul.hSMul β α α _)] :
    Stable (@HSMul.hSMul β (Matrix m n α) (Matrix m n α) _) :=
  stable (@HSMul.hSMul β (m → n → α) (m → n → α) _)

instance : Stable (@Matrix.transpose m n α) := by
  change Stable (fun X : Matrix m n α => Matrix.of fun i j => X j i)
  ac_sync

instance {o : Type*} [Rel o] : Stable (@Matrix.submatrix l m n o α) := by
  change Stable (fun (X : Matrix m n α) (f : l → m) (g : o → n) =>
    Matrix.of fun i j => X (f i) (g j))
  ac_sync

instance : Stable (@Matrix.map m n α β) := by
  change Stable (fun (X : Matrix m n α) (f : α → β) =>
    Matrix.of fun i j => f (X i j))
  ac_sync

instance [Rigid n] [DecidableEq n] [Zero α] [Stable (0 : α)] :
    Stable (@Matrix.diagonal n α _ _) := by
  unfold Matrix.diagonal
  ac_sync

instance [Rigid n] [DecidableEq n] [Zero α] [Stable (0 : α)]
    [One α] [Stable (1 : α)] : Stable (1 : Matrix n n α) := by
  change Stable (Matrix.diagonal (fun _ : n => (1 : α)))
  ac_sync

instance [Discrete m] [Fintype m] [Mul α] [AddCommMonoid α] [Stable (0 : α)]
    [Stable (@HAdd.hAdd α α α _)] [Stable (@HMul.hMul α α α _)] :
    Stable (@HMul.hMul (Matrix l m α) (Matrix m n α) (Matrix l n α) _) := by
  change Stable (fun (X : Matrix l m α) (Y : Matrix m n α) =>
    Matrix.of fun i j => ∑ k, X i k * Y k j)
  ac_sync

section
variable [NonUnitalNonAssocSemiring α] [Stable (0 : α)]
  [Stable (@HAdd.hAdd α α α _)] [Stable (@HMul.hMul α α α _)]

instance [Discrete n] [Fintype n] : Stable (@Matrix.mulVec m n α _ _) := by
  unfold Matrix.mulVec
  ac_sync

instance [Discrete m] [Fintype m] : Stable (@Matrix.vecMul m n α _ _) := by
  unfold Matrix.vecMul
  ac_sync
end

instance [Discrete n] [DecidableEq n] [Fintype n] [CommRing α]
    [Stable (0 : α)] [Stable (1 : α)]
    [Stable (@HAdd.hAdd α α α _)] [Stable (@HMul.hMul α α α _)] [Stable (@Neg.neg α _)] :
    Stable (@Matrix.det n _ _ α _) := by
  let := plain (Equiv.Perm n)
  let eps (σ : Equiv.Perm n) : ℤ := Equiv.Perm.sign σ
  rw [show (@Matrix.det n _ _ α _) =
    fun X => ∑ σ, (eps σ : α) * ∏ i, X (σ i) i from funext Matrix.det_apply']
  ac_sync

/-! ## Units (including GL) -/

section

variable [Monoid α]

instance : Rel αˣ := via fun u => ((u : α), (↑u⁻¹ : α))

instance : Stable (@Units.val α _) := ⟨fun _ _ h => h.1⟩
instance : Stable (@Units.inv α _) := ⟨fun _ _ h => h.2⟩
instance : Stable (@Inv.inv αˣ _) := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩

instance [Rigid α] : Rigid αˣ :=
  rigid_of_injective Units.val Units.val_injective (stable _)

instance [Discrete α] : Discrete αˣ :=
  discrete_of_injective (fun u => ((u : α), (↑u⁻¹ : α)))
    (fun _ _ h => Units.ext (congrArg Prod.fst h)) .rfl

instance [Stable (1 : α)] : Stable (1 : αˣ) :=
  ⟨fun M => ⟨constant (1 : α) M, constant (1 : α) M⟩⟩

variable [Stable (@HMul.hMul α α α _)]

instance : Stable (@HMul.hMul αˣ αˣ αˣ _) :=
  ⟨fun _ _ hx _ hy =>
    ⟨hx.1.map₂ hy.1 HMul.hMul, hy.2.map₂ hx.2 HMul.hMul⟩⟩

variable [Full α] [Rigid α] [Stable (1 : α)]

instance : Full αˣ := by
  let P (p : α × α) := p.1 * p.2 = 1 ∧ p.2 * p.1 = 1
  have h : Stable P := by unfold P; ac_sync
  let f (z : Subtype P) : αˣ :=
    ⟨z.val.1, z.val.2, z.property.1, z.property.2⟩

  exact full_of_surjective f
    (fun u => ⟨⟨(u.val, u.inv), u.val_inv, u.inv_val⟩, rfl⟩)
    ⟨fun _ _ hx => hx⟩

lemma sync_units_val {x : Option ℕ → αˣ} (hx : Sync L (fun i => (x i : α))) : Sync L x :=
  sync_graph (r := fun i (y : αˣ) => (y : α) = (x i : α)) (by ac_sync)
    (fun _ _ => Units.val_injective.eq_iff)

instance : Stable (@IsUnit α _) := by
  unfold IsUnit
  ac_sync

end

open scoped Matrix

section
variable [Discrete n] [Fintype n] [DecidableEq n]

example : Full (GL n ℂ) := inferInstance
example : Stable (fun (g h : GL n ℂ) (i j : n) => (g*h)⁻¹ i j) := by ac_sync
end

instance [Discrete n] [Fintype n] [DecidableEq n] :
    Stable (@Inv.inv (Matrix n n ℂ) _) := by
  classical
  refine ⟨fun M x hx => sync_graph (r := fun i y =>
    if IsUnit (x i) then y * x i = 1 else y = 0) (by ac_sync) ?_⟩
  change ∀ i y, _ ↔ y = (x i)⁻¹
  intro i y
  by_cases h : IsUnit (x i)
  · rw [ite_eq_left h]
    have e := Matrix.nonsing_inv_mul (x i) ((Matrix.isUnit_iff_isUnit_det _).mp h)
    exact ⟨fun hy => h.mul_right_cancel (hy.trans e.symm), fun hy => hy.symm ▸ e⟩
  · rw [ite_eq_right h, Matrix.nonsing_inv_apply_not_isUnit _
      ((Matrix.isUnit_iff_isUnit_det _).not.mp h)]

/-! ## Substructures -/

section
variable [Group α]

instance : Rel (Subgroup α) := via SetLike.coe

instance : Stable (@SetLike.coe (Subgroup α) α _) := ⟨fun _ _ h => h⟩

instance : Stable (@Membership.mem α (Subgroup α) _) := ⟨fun _ _ h => h⟩

instance [Full α] : Rigid (Subgroup α) :=
  rigid_of_injective SetLike.coe SetLike.coe_injective (stable _)

instance [Full α] : Stable (@LE.le (Subgroup α) _) := by
  change Stable (fun g h : Subgroup α => ∀ x, x ∈ g → x ∈ h)
  ac_sync

end

section
variable {R : Type*} [Semiring R] [AddCommMonoid α] [Module R α]

instance : Rel (Submodule R α) := via SetLike.coe

instance : Stable (@SetLike.coe (Submodule R α) α _) := ⟨fun _ _ h => h⟩

instance : Stable (@Membership.mem α (Submodule R α) _) := ⟨fun _ _ h => h⟩

instance [Full α] : Rigid (Submodule R α) :=
  rigid_of_injective SetLike.coe SetLike.coe_injective (stable _)

instance [Full α] : Stable (@LE.le (Submodule R α) _) := by
  change Stable (fun g h : Submodule R α => ∀ x, x ∈ g → x ∈ h)
  ac_sync

end

end OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps
