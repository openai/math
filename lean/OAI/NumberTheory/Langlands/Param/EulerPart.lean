module

public import OAI.NumberTheory.Langlands.Param.Parts
public import OAI.NumberTheory.Langlands.Param.SpFixed

/-!
# Euler part and unramified parameters
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open Langlands

open Langlands.WeilDegree Langlands.HasTime

variable {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W]
  (P Q : Param (W × SU2)) (A : Param W) (s : ℂ)

/-! ### Inertia -/

theorem char_weilPart_on_inertia {g : W} (hg : g ∈ inertia W) :
    P.weilPart.char g = P.char (g, 1) := by
  induction P using sp_induction with
  | zero => simp
  | add => simp [*]
  | sp A h _ =>
    rw [weilPart_sp, sp_eq_box, char_box]
    simp [time_eq, show deg g = 0 from hg, mul_comm]

theorem comp_weilPart_inertia :
    P.weilPart.comp (inertia W).subtypeₜ =
      (P.comp (.inl ..)).comp (inertia W).subtypeₜ := by
  ext g
  exact P.char_weilPart_on_inertia g.property

theorem trivialOn_expChar_inertia : (line (expChar W s)).TrivialOn (inertia W) := by
  rw [trivialOn_iff_char]
  intro g hg
  simp [time_eq, show deg g = 0 from hg]

theorem fixed_inertia_twist :
    (A.twist s).fixed (inertia W) = (A.fixed (inertia W)).twist s :=
  (trivialOn_expChar_inertia s).fixed_mul A

@[simp] theorem trivialOn_twist_inertia :
    (A.twist s).TrivialOn (inertia W) ↔ A.TrivialOn (inertia W) := by
  rw [← fixed_eq_self, fixed_inertia_twist, twist_inj, fixed_eq_self]

theorem weilPart_fixed_inertia :
    (P.fixed ((inertia W).prod ⊥)).weilPart = P.weilPart.fixed (inertia W) := by
  induction P using sp_induction with
  | zero => simp
  | add => simp [*]
  | sp =>
    rw [fixed_sp_bot, weilPart_sp, weilPart_sp]
    simp [fixed_inertia_twist]

theorem kerPart_fixed_inertia :
    (P.fixed ((inertia W).prod ⊥)).kerPart = P.kerPart.fixed (inertia W) := by
  induction P using sp_induction with
  | zero => simp
  | add => simp [*]
  | sp => rw [fixed_sp_bot, kerPart_sp, kerPart_sp, fixed_inertia_twist]

theorem trivialOn_kerPart_inertia :
    P.kerPart.TrivialOn (inertia W) ↔ P.TrivialOn ((inertia W).prod ⊥) := by
  induction P using sp_induction with
  | zero => simp
  | add => simp [*]
  | sp => rw [kerPart_sp, trivialOn_twist_inertia, trivialOn_sp_bot]

theorem trivialOn_weilPart_inertia :
    P.weilPart.TrivialOn (inertia W) ↔ P.TrivialOn ((inertia W).prod ⊥) := by
  rw [← fixedDim_eq_dim, ← dim_fixed, ← weilPart_fixed_inertia, dim_weilPart, dim_weilPart,
    dim_fixed, fixedDim_eq_dim]

/-! ### Euler part -/

@[simp] theorem eulerPart_zero : (0 : Param (W × SU2)).eulerPart = 0 := by simp [eulerPart]

@[simp] theorem eulerPart_one : (1 : Param (W × SU2)).eulerPart = 1 := by simp [eulerPart]

@[simp] theorem eulerPart_add : (P + Q).eulerPart = P.eulerPart + Q.eulerPart := by simp [eulerPart]

/-- The additive map for `eulerPart`. -/
def eulerPartHom : Param (W × SU2) →+ Param W where
  toFun x := x.eulerPart
  map_zero' := eulerPart_zero ..
  map_add' _ _ := eulerPart_add ..

@[simp] theorem eulerPartHom_apply (x : Param (W × SU2)) : eulerPartHom x = x.eulerPart := rfl

@[simp] theorem eulerPart_sum {ι : Type*} (s : Finset ι) (p : ι → Param (W × SU2)) :
    (∑ i ∈ s, p i).eulerPart = ∑ i ∈ s, (p i).eulerPart :=
  map_sum eulerPartHom p s

@[simp] theorem eulerPart_multiset_sum (s : Multiset (Param (W × SU2))) :
    s.sum.eulerPart = (s.map (·.eulerPart)).sum :=
  map_multiset_sum eulerPartHom s

@[simp] theorem eulerPart_nsmul (n : ℕ) (x : Param (W × SU2)) :
    (n • x).eulerPart = n • x.eulerPart :=
  map_nsmul eulerPartHom n x

theorem eulerPart_sp (h : ℕ) :
    (A.sp h).eulerPart = (A.fixed (inertia W)).twist ((h : ℂ)/2) := by
  rw [eulerPart, kerPart_sp, fixed_inertia_twist]

@[simp] theorem eulerPart_sp_zero : (A.sp 0).eulerPart = A.fixed (inertia W) := by
  simp [eulerPart_sp]

theorem dim_eulerPart_sp (h : ℕ) :
    (A.sp h).eulerPart.dim = A.fixedDim (inertia W) := by simp [eulerPart_sp]

theorem eulerPart_le_kerPart : P.eulerPart ≤ P.kerPart :=
  fixed_le ..

theorem eulerPart_le : P.eulerPart ≤ P.weilPart :=
  P.eulerPart_le_kerPart.trans P.kerPart_le

@[simp] theorem trivialOn_eulerPart : P.eulerPart.TrivialOn (inertia W) :=
  trivialOn_fixed ..

theorem dim_eulerPart_le : P.eulerPart.dim ≤ P.dim := by
  simpa using dim_le P.eulerPart_le

@[simp] theorem eulerPart_twist :
    (P.twist s).eulerPart = P.eulerPart.twist s := by
  rw [eulerPart, kerPart_twist, fixed_inertia_twist, eulerPart]

@[simp] theorem dim_eulerPart_dual :
    P.dual.eulerPart.dim = P.eulerPart.dim := by
  induction P using sp_induction with
  | zero => simp
  | add => simp [*]
  | sp => rw [dual_sp, dim_eulerPart_sp, dim_eulerPart_sp, fixedDim_dual]

theorem euler_part_telescoping :
    (P.weilPart.fixed (inertia W)).twist 1 + P.dual.eulerPart.dual =
      P.weilPart.fixed (inertia W) + P.eulerPart.twist 1 := by
  simp only [eulerPart, ← fixed_dual, ← fixed_inertia_twist,
    ← fixed_add, weilPart_telescoping]

/-! ### Unramified -/

@[simp] theorem unramified_zero : (0 : Param (W × SU2)).Unramified :=
  trivialOn_zero ..

@[simp] theorem unramified_one : (1 : Param (W × SU2)).Unramified :=
  trivialOn_one ..

@[simp] theorem unramified_add :
    (P + Q).Unramified ↔ P.Unramified ∧ Q.Unramified :=
  trivialOn_add ..

@[simp] theorem unramified_multiset_sum (t : Multiset (Param (W × SU2))) :
    t.sum.Unramified ↔ ∀ X ∈ t, X.Unramified :=
  trivialOn_multiset_sum ..

@[simp] theorem unramified_sum {ι : Type*} (t : Finset ι) (p : ι → Param (W × SU2)) :
    (∑ i ∈ t, p i).Unramified ↔ ∀ i ∈ t, (p i).Unramified :=
  trivialOn_sum ..

@[simp] theorem unramified_dual :
    P.dual.Unramified ↔ P.Unramified :=
  trivialOn_dual ..

theorem unramified_iff :
    P.Unramified ↔ ∃ B : Param W, B.TrivialOn (inertia W) ∧ P = B.sp 0 :=
  trivialOn_prod_top ..

@[simp] theorem unramified_sp_zero :
    (A.sp 0).Unramified ↔ A.TrivialOn (inertia W) :=
  trivialOn_sp_zero_top ..

theorem unramified_sp (h : ℕ) (ha : A ≠ 0) :
    (A.sp h).Unramified ↔ h = 0 ∧ A.TrivialOn (inertia W) :=
  trivialOn_sp_top _ _ _ ha

theorem unramified_iff_spFactors :
    P.Unramified ↔ ∀ b ∈ P.spFactors, b.2 = 0 ∧ b.1.TrivialOn (inertia W) := by
  have hn b (hb : b ∈ P.spFactors) := (P.mem_spFactors.mp hb).1.ne_zero
  calc
    _ ↔ (P.spFactors.map (fun b : Param W × ℕ => b.1.sp b.2)).sum.Unramified := by rw [sum_spFactors]
    _ ↔ _ := by
      rw [unramified_multiset_sum]
      constructor
      · intro h b hb
        exact (unramified_sp _ _ (hn b hb)).mp (h _ (Multiset.mem_map.mpr ⟨b, hb, rfl⟩))
      · intro h X hx
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hx
        exact (unramified_sp _ _ (hn b hb)).mpr (h b hb)

namespace Unramified
variable {P Q}

theorem mul (hp : P.Unramified) (hq : Q.Unramified) : (P * Q).Unramified :=
  TrivialOn.mul hp hq

theorem add (hp : P.Unramified) (hq : Q.Unramified) : (P + Q).Unramified :=
  TrivialOn.add hp hq

theorem dual (hp : P.Unramified) : P.dual.Unramified :=
  TrivialOn.dual hp

theorem of_le (hq : Q.Unramified) (h : P ≤ Q) : P.Unramified :=
  TrivialOn.of_le hq h

theorem sp_weilPart (hp : P.Unramified) : P.weilPart.sp 0 = P := by
  obtain ⟨_, -, rfl⟩ := (unramified_iff _).mp hp
  rw [weilPart_sp_zero]

theorem trivialOn_weilPart (hp : P.Unramified) : P.weilPart.TrivialOn (inertia W) :=
  (unramified_sp_zero _).mp (by rw [hp.sp_weilPart]; exact hp)

theorem eulerPart_eq (hp : P.Unramified) : P.eulerPart = P.weilPart := by
  obtain ⟨_, ha, rfl⟩ := (unramified_iff _).mp hp
  rw [eulerPart_sp_zero, ha.fixed, weilPart_sp_zero]

theorem dim_eulerPart (hp : P.Unramified) : P.eulerPart.dim = P.dim := by
  rw [hp.eulerPart_eq, dim_weilPart]

theorem kerPart_eq (hp : P.Unramified) : P.kerPart = P.weilPart := by
  obtain ⟨_, -, rfl⟩ := (unramified_iff _).mp hp
  rw [kerPart_sp_zero, weilPart_sp_zero]

theorem comp_inl (hp : P.Unramified) : P.comp (.inl ..) = P.weilPart := by
  obtain ⟨_, -, rfl⟩ := (unramified_iff _).mp hp
  simp

theorem eulerPart_mul (hp : P.Unramified) (Q : Param (W × SU2)) :
    (P * Q).eulerPart = P.eulerPart * Q.eulerPart := by
  obtain ⟨_, ha, rfl⟩ := (unramified_iff _).mp hp
  rw [eulerPart_sp_zero, ha.fixed, eulerPart, kerPart_mul, ha.fixed_mul, eulerPart]

end Unramified

theorem dim_eulerPart_eq :
    P.eulerPart.dim = P.dim ↔ P.Unramified := by
  refine ⟨fun he => ?_, Unramified.dim_eulerPart⟩
  have hek := eq_of_le_of_dim_le P.eulerPart_le_kerPart (he.symm ▸ P.dim_kerPart_le)
  rw [unramified_iff]
  exact ⟨_, P.trivialOn_eulerPart, by rw [hek]; exact P.dim_kerPart_eq.mp (hek ▸ he)⟩

@[simp] theorem unramified_twist :
    (P.twist s).Unramified ↔ P.Unramified := by
  rw [← dim_eulerPart_eq, eulerPart_twist, dim_twist, dim_twist, dim_eulerPart_eq]

/-- The largest unramified subparameter. -/
theorem fixed_unramified :
    P.fixed ((inertia W).prod ⊤) = ((P.multSp 0).fixed (inertia W)).sp 0 :=
  fixed_prod_top ..

end OAI.NumberTheory.Langlands.Param
