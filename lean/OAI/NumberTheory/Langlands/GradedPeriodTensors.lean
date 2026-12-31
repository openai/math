module

public import OAI.NumberTheory.Langlands.DeRhamPeriodDimensions

/-!
# Graded period tensors
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {i : G →* Gp p}
    {E : Type} [Field E] [Algebra ℚ_[p] E] {m n : ℤ}

local notation "k" => ℚ_[p]

namespace Cp

variable (i)

abbrev rep : Representation k G (Cp p) :=
  (Representation.ofDistribMulAction k (Gp p) (Cp p)).comp i

theorem action : PeriodAction (rep i) :=
  ⟨fun g => smul_one (i g), fun g => smul_mul' (i g)⟩

def base : fixedBase i →ₐ[k] Cp p :=
  (IsScalarTower.toAlgHom k (QpBar p) (Cp p)).comp (fixedBase i).val

/-- Eigen-character of grade n of de Rham periods. -/
def weight (n : ℤ) (g : G) : Cp p :=
  algebraMap k (Cp p) (cycloQ _ p (i g) ^ (-n))

end Cp

variable [PeriodRings] [PeriodRingModel]

namespace PT

variable {X : Type} [AddCommGroup X] [Module E X]

variable (p E X) in
/-- The coefficient map, intended for use on filtered elements at n. -/
def lead (n : ℤ) : PT k E X (BdR p) →ₗ[E] PT k E X (Cp p) :=
  map LinearMap.id (BdR.coeff p n)

@[simp] theorem lead_tmul (n : ℤ) (x : X) (a : BdR p) :
    lead p E X n (tmul k E x a) = tmul k E x (BdR.coeff p n a) :=
  map_tmul ..

theorem lead_rmul {a : BdR p} (ha : a ∈ BdR.fil p m)
    {x : PT k E X (BdR p)} (hx : x ∈ fil p E X n) :
    lead p E X (m + n) (rmul k E X a x) =
      rmul k E X (BdR.coeff p m a) (lead p E X n x) := by
  refine fil_induction ?_ ?_ ?_ x hx
  · simp
  · intro y b hb
    rw [rmul_tmul, lead_tmul, lead_tmul, rmul_tmul, BdR.coeff_mul ha hb]
  · intro y _ z _ ih ih'
    rw [map_add, map_add, ih, ih', map_add, map_add]

theorem exists_lead_eq (n : ℤ) (y : PT k E X (Cp p)) :
    ∃ x ∈ fil p E X n, lead p E X n x = y := by
  induction y using induction_on with
  | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  | add _ _ ih ih' =>
    obtain ⟨y, hy, rfl⟩ := ih
    obtain ⟨z, hz, rfl⟩ := ih'
    exact ⟨_, Submodule.add_mem _ hy hz, map_add _ y z⟩
  | tmul x c =>
    obtain ⟨a, ha, rfl⟩ := BdR.exists_coeff_eq n c
    exact ⟨_, tmul_mem_fil _ ha, lead_tmul ..⟩

theorem lead_zero {x : PT k E X (BdR p)} (hx : x ∈ fil p E X (n + 1)) :
    lead p E X n x = 0 := by
  refine fil_induction (map_zero _) ?_ ?_ x hx
  · intro y a ha
    have h := BdR.fil_anti p (show n ≤ n + 1 by omega) ha
    rw [lead_tmul, (BdR.coeff_eq_zero h).mpr ha, map_zero]
  · intro y _ z _ ih ih'; rw [map_add, ih, ih', add_zero]

theorem lead_eq_zero {x : PT k E X (BdR p)} (hx : x ∈ fil p E X n) :
    lead p E X n x = 0 ↔ x ∈ fil p E X (n + 1) := by
  refine ⟨?_, lead_zero⟩
  obtain ⟨x, rfl⟩ := hx
  let f := Submodule.inclusion (BdR.fil_anti p (show n ≤ n + 1 by omega))
  let g := (BdR.coeff p n).comp (BdR.fil p n).subtype
  have he : Function.Exact f g := by
    intro x
    refine (BdR.coeff_eq_zero x.prop).trans ⟨fun h => ⟨⟨x, h⟩, rfl⟩, ?_⟩
    rintro ⟨y, rfl⟩; exact y.prop
  unfold lead
  rw [map_map]
  intro h
  obtain ⟨y, rfl⟩ := (exact_right E X he x).mp h
  rw [map_map]
  exact ⟨_, rfl⟩

theorem exists_lead [FiniteDimensional E X]
    {x : PT k E X (BdR p)} (hx : x ≠ 0) :
    ∃ n, x ∈ fil p E X n ∧ lead p E X n x ≠ 0 := by
  obtain ⟨m, hm⟩ := exists_mem_fil x
  by_contra! hh
  refine hx (eq_zero_of_forall_mem_fil x fun n => ?_)
  rcases le_total n m with h | h
  · exact fil_anti h hm
  induction n, h using Int.leInduction with
  | base => exact hm
  | succ _ _ ih => exact (lead_eq_zero ih).mp (hh _ ih)

theorem lead_base (c : fixedBase i) {x : PT k E X (BdR p)} (hx : x ∈ fil p E X n) :
    lead p E X n (rmul k E X (BdR.base i c) x) =
      rmul k E X (Cp.base i c) (lead p E X n x) := by
  have h := lead_rmul (BdR.bar_mem_fil c.val) hx
  rw [zero_add, BdR.coeff_bar] at h
  exact h

end PT

namespace FRep

variable {X : FRep E G}

theorem diag_mem_fil (g : G) {x : PT k E X (BdR p)} (hx : x ∈ PT.fil p E X n) :
    X.diag (BdR.rep i) g x ∈ PT.fil p E X n := by
  refine PT.fil_induction ?_ ?_ ?_ x hx
  · simp
  · intro y a ha; rw [diag_tmul]; exact PT.tmul_mem_fil _ (BdR.smul_mem_fil _ ha)
  · intro y _ z _ ih ih'; rw [map_add]; exact Submodule.add_mem _ ih ih'

theorem diag_lead (g : G) {x : PT k E X (BdR p)} (hx : x ∈ PT.fil p E X n) :
    X.diag (Cp.rep i) g (PT.lead p E X n x) =
      PT.rmul k E X (Cp.weight i n g) (PT.lead p E X n (X.diag (BdR.rep i) g x)) := by
  refine PT.fil_induction ?_ ?_ ?_ x hx
  · simp
  · intro y a ha
    rw [PT.lead_tmul, diag_tmul, diag_tmul, PT.lead_tmul, PT.rmul_tmul,
      show BdR.rep i g a = i g • a from rfl, BdR.coeff_smul _ ha, Cp.weight,
      ← Algebra.smul_def, zpow_neg, inv_smul_smul₀ (zpow_ne_zero n (cycloQ_ne_zero _ _))]
    rfl
  · intro y _ z _ ih ih'
    rw [map_add, map_add, ih, ih', map_add, map_add, map_add]

variable (X i) in
/-- Grade-n semiperiod condition in the Cp tensor. -/
def HTGrade (n : ℤ) (y : PT k E X (Cp p)) : Prop :=
  ∀ g, X.diag (Cp.rep i) g y = PT.rmul k E X (Cp.weight i n g) y

theorem lead_grade {x : PT k E X (BdR p)} (hx : x ∈ X.DdRFil i n) :
    X.HTGrade i n (PT.lead p E X n x) :=
  fun g => by rw [diag_lead g hx.2, hx.1 g]

theorem base_mul_mem_DdRFil (c : fixedBase i) {x : PT k E X (BdR p)}
    (hx : x ∈ X.DdRFil i n) :
    PT.rmul k E X (BdR.base i c) x ∈ X.DdRFil i n := by
  have h := PT.rmul_mem_fil (BdR.bar_mem_fil c.val) hx.2
  rw [zero_add] at h
  exact ⟨(BdR.action i).rmul_mem_periods X (BdR.base_fixed c) hx.1, h⟩

end FRep
end OAI.NumberTheory.Langlands
