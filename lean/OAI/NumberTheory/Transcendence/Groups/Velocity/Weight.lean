module

public import OAI.NumberTheory.Transcendence.Groups.Velocity.Lie
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Exhaust
public import OAI.NumberTheory.Transcendence.Groups.Lie.Cochar
import OAI.NumberTheory.Transcendence.Groups.RSys.Rational

/-!
# Creating and projecting velocities via weights
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

section Map

variable {K : Type} [Field K] [Algebra K ℂ]
variable {m n : Type} [Fintype m] [Fintype n]

theorem DefinedOver.entrywise_mem {U : Submodule ℂ (Matrix m n ℂ)}
    (h : DefinedOver K (SetLike.coe U)) (φ : ℂ →ₗ[K] ℂ)
    {x : Matrix m n ℂ} (hx : x ∈ U) : x.map φ ∈ U := by
  suffices ∀ c : ℂ, (c • x).map φ ∈ U by simpa using this 1
  rw [← h.span_rat_matrix] at hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    intro c
    rw [smul_add, Matrix.map_add]
    · exact add_mem (hx c) (hy c)
    · exact _root_.map_add φ
  | smul c x _ hx =>
    intro d
    rw [smul_smul]
    exact hx _
  | mem x hx =>
    intro c
    convert U.smul_mem (φ c) hx.1 using 1
    ext i j
    change φ (c * x i j) = φ c * x i j
    obtain ⟨a, ha⟩ := isRationalPoint_iff.mp (isRationalPoint_matrix_iff.mp hx.2 i j)
    rw [mul_comm c _, mul_comm (φ c) _, ← ha,
      ← Algebra.smul_def, ← Algebra.smul_def, map_smul]

end Map

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*} {p : Pred K I}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : RSys K I n}

/-- Simultaneously apply a rational-linear functional to velocity entries.
This uses that all the groups (and hence Lie algebras) are defined over ℚ. -/
theorem Pred.IsGeneric.velocity_map (hp : p.IsGeneric) (φ : ℂ →ₗ[ℚ] ℂ) (D : CDer) :
    ∃ E : CDer, ∀ {n : Type} [DecidableEq n] [Fintype n] {X : RSys K I n},
      p X → X.velocity E = (X.velocity D).map φ := by
  refine hp.exists_velocity (fun X => (X.velocity D).map φ) ?_ ?_
  · intros
    rw [velocity_sum, fromBlocks_map]
    simp
  · intro n _ _ X hx
    exact DefinedOver.entrywise_mem (U := (lieOf X.group).toSubmodule)
      X.definedOver_group.lieOf φ ((hp.generic hx).velocity_mem hp.alg D)

variable {h : HT → I}

/-- A generic class of systems with exhaustive Hodge splitting. -/
structure Pred.IsHGeneric (p : Pred K I) (h : HT → I) : Prop extends p.IsGeneric where
  exhausts {n : Type} [DecidableEq n] [Fintype n] {X : RSys K I n} :
    p X → X.Exhausts h

theorem Pred.IsHGeneric.velocity_cochar (hp : p.IsHGeneric h) (u : ℂˣ →* HT)
    (hu : Regular u) :
    ∃ D : CDer, ∀ {n : Type} [DecidableEq n] [Fintype n] {X : RSys K I n},
      p X → X.velocity D = cocharDeriv (fun t => X.T (h (u t))) := by
  refine hp.toIsGeneric.exists_velocity
    (fun X => cocharDeriv (fun t => X.T (h (u t)))) ?_ ?_
  · intro n m _ _ _ _ X Y hx hy
    exact cocharDeriv_of_fromBlocks _ _ ((hp.exhausts hx).regular.comp' hu)
      ((hp.exhausts hy).regular.comp' hu) _ (fun _ => glSum_val _)
  · intro n _ _ X hx
    exact cocharDeriv_mem ((hp.exhausts hx).hom.comp u)
      ((hp.exhausts hx).regular.comp' hu) (fun t => X.T_mem_group _)

def wtInf (X : RSys K I n) (h : HT → I) : Matrix n n ℂ :=
  cocharDeriv (fun t => X.T (h (t,t)))

theorem Pred.IsHGeneric.velocity_weight (hp : p.IsHGeneric h) :
    ∃ D : CDer, ∀ {n : Type} [DecidableEq n] [Fintype n] {X : RSys K I n},
      p X → X.velocity D = X.wtInf h :=
  hp.velocity_cochar ((MonoidHom.id _).prod (MonoidHom.id _)) (regular_id.prodMk regular_id)

theorem Pred.IsHGeneric.velocity_map_weight (hp : p.IsHGeneric h) (φ : ℂ →ₗ[ℚ] ℂ) :
    ∃ D : CDer, ∀ {n : Type} [DecidableEq n] [Fintype n] {X : RSys K I n},
      p X → X.velocity D = (X.wtInf h).map φ := by
  obtain ⟨D,hD⟩ := hp.velocity_weight
  obtain ⟨E,hE⟩ := hp.toIsGeneric.velocity_map φ D
  exact ⟨E, fun hx => (hE hx).trans (by rw [hD hx])⟩

theorem wt_inf_act (hx : X.Exhausts h) {v : n → ℂ} {w : ℤ}
    (hv : ∀ t : ℂˣ, (X.T (h (t,t))).val *ᵥ v = ((t : ℂ) ^ w) • v) :
    X.wtInf h *ᵥ v = (w : ℂ) • v :=
  cocharDeriv_mulVec_of_char _ (hx.regular.comp' (regular_id.prodMk regular_id)) _ _ hv

theorem weight_of_piece {v : n → ℂ} {i : ℤ × ℤ}
    (hv : v ∈ X.hodgePiece h i) (t : ℂˣ) :
    (X.T (h (t,t))).val *ᵥ v = ((t : ℂ) ^ (i.1 + i.2)) • v := by
  rw [mem_hodgePiece.mp hv, hodgeChar_apply, zpow_add₀ t.ne_zero]

theorem wtInf_piece (hx : X.Exhausts h) {v : n → ℂ} {i : ℤ × ℤ}
    (hv : v ∈ X.hodgePiece h i) :
    X.wtInf h *ᵥ v = ((i.1 + i.2 : ℤ) : ℂ) • v :=
  wt_inf_act hx (weight_of_piece hv)

/-! Projecting to a weight -/

/-- `t^w` coefficient (only applied to Laurent polynomials). -/
abbrev wtCoeff (w : ℤ) : (ℂˣ → ℂ) →ₗ[ℂ] ℂ := charCoeff (zpowGroupHom w)

theorem wtCoeff_zpow (w n : ℤ) :
    wtCoeff w (fun t => (t : ℂ) ^ n) = if n = w then 1 else 0 := by
  have : (fun t : ℂˣ => (t : ℂ) ^ n) = charFn (zpowGroupHom n) := by
    ext
    symm
    exact Units.val_zpow_eq_zpow_val _ _
  rw [this]
  split_ifs with h
  · subst w
    exact charCoeff_charFn _
  · exact charCoeff_charFn_of_ne (zpowGroupHom_injective.ne (Ne.symm h))

theorem wtCoeff_monomial (w n : ℤ) (c : ℂ) :
    wtCoeff w (fun t => (t : ℂ) ^ n * c) = if n = w then c else 0 := by
  simp_rw [mul_comm _ c]
  rw [show (fun t : ℂˣ => c * (t : ℂ) ^ n) = c • fun t : ℂˣ => (t : ℂ) ^ n from rfl,
    map_smul, wtCoeff_zpow, smul_eq_mul]
  split <;> simp

/-- Velocity orbit under weight scaling. -/
def wtAct (X : RSys K I n) (h : HT → I) (t : ℂˣ)
    (A : Matrix n n ℂ) : Matrix n n ℂ :=
  (X.T (h (t,t))).val * A * ((X.T (h (t,t)))⁻¹).val

/-- The velocity of E is weight w part of that of D. -/
structure VelocityPart (X : RSys K I n) (h : HT → I) (w : ℤ) (D E : CDer) : Prop where
  eig (i j : n) : X.velocity E i j =
    wtCoeff w (fun t => X.wtAct h t (X.velocity D) i j)
  dR (i j : n) : X.velocityR E i j =
    wtCoeff w (fun t => X.dR X (X.wtAct h t (X.velocity D)) i j)

theorem Pred.IsGeneric.velocity_part (hp : p.IsGeneric) (h : HT → I) (w : ℤ) (D : CDer) :
    ∃ E : CDer, ∀ {n : Type} [DecidableEq n] [Fintype n] {X : RSys K I n},
      p X → X.VelocityPart h w D E := by
  choose f hf using fun t : ℂˣ => hp.velocity_conj_T (h (t,t)) D
  refine ⟨CDer.combine (wtCoeff w) f, ?_⟩
  intro n _ _ X hx
  constructor
  · intro i j
    rw [velocity_combine]
    simp_rw [fun t => hf t hx]
    rfl
  · intro i j
    rw [velocityR_combine]
    congr 1
    funext t
    rw [← dR_velocity, hf t hx]
    rfl

namespace VelocityPart

variable {w : ℤ} {D E : CDer}

theorem of_weight (hE : X.VelocityPart h w D E) (w' : ℤ)
    (hD : ∀ t, X.wtAct h t (X.velocity D) = ((t : ℂ) ^ w') • X.velocity D) :
    X.velocity E = if w' = w then X.velocity D else 0 := by
  ext i j
  simp only [hE.eig, hD, Matrix.smul_apply, smul_eq_mul, wtCoeff_monomial]
  split <;> rfl

theorem mulVec (hE : X.VelocityPart h w D E) {a : ℤ} {v : n → ℂ}
    (hv : ∀ t : ℂˣ, (X.T (h (t,t))).val *ᵥ v = ((t : ℂ) ^ a) • v) (i : n) :
    (X.velocity E *ᵥ v) i = wtCoeff w (fun t =>
      (t : ℂ) ^ (-a) * ((X.T (h (t,t))).val *ᵥ (X.velocity D *ᵥ v)) i) := by
  have hL (t : ℂˣ) :
      ((X.T (h (t,t)))⁻¹).val *ᵥ v = ((t : ℂ) ^ (-a)) • v := by
    have e := hv t
    rw [zpow_neg]
    apply (eq_inv_smul_iff₀ (zpow_ne_zero _ t.ne_zero)).mpr
    rw [← mulVec_smul, ← e, mulVec_mulVec, Units.inv_mul, one_mulVec]
  calc
    _ = wtCoeff w (fun t => (X.wtAct h t (X.velocity D) *ᵥ v) i) := by
      simp only [Matrix.mulVec, dotProduct, hE.eig]
      simp_rw [mul_comm _ (v _), ← smul_eq_mul, ← map_smul, ← map_sum]
      exact congrArg _ (funext fun _ => Finset.sum_apply ..)
    _ = _ := by
      congr 1
      funext t
      rw [wtAct, ← mulVec_mulVec, hL, mulVec_smul, ← mulVec_mulVec]
      rfl

/-- If the system's weights range from `lo` to `hi` and `w < lo - hi`,
the projection vanishes. -/
theorem zero_low (hE : X.VelocityPart h w D E) {lo hi : ℤ}
    (hl : X.W h (lo - 1) = ⊥) (hh : X.W h hi = ⊤)
    (hw : w < lo - hi) :
    X.velocity E = 0 := by
  rw [ext_iff_mulVec]
  simp_rw [Matrix.zero_mulVec]
  have elim {P : (n → ℂ) → Prop} (v : n → ℂ)
      (mem : ∀ i : ℤ × ℤ, i.1 + i.2 ≤ hi → ∀ v ∈ X.hodgePiece h i, P v)
      (zero : P 0) (add : ∀ a b, P a → P b → P (a + b)) : P v :=
    Submodule.iSup_induction _ (show v ∈ X.W h hi by rw [hh]; trivial)
      (motive := P)
      (fun i _ hu => Submodule.iSup_induction _ hu (motive := P) (mem i) zero add)
      zero add
  intro v
  refine elim (P := fun v => X.velocity E *ᵥ v = 0) v ?_ (by simp)
    (fun a b ha hb => by rw [mulVec_add, ha, hb, add_zero])
  intro i hi x hx
  ext k
  rw [hE.mulVec (weight_of_piece hx)]
  refine elim (P := fun y => wtCoeff w (fun t =>
    (t : ℂ) ^ (-(i.1+i.2)) * ((X.T (h (t,t))).val *ᵥ y) k) = 0) _ ?_ ?_ ?_
  · intro j _ y hy
    simp_rw [weight_of_piece hy, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      ← zpow_add₀ (Units.ne_zero _)]
    rw [wtCoeff_monomial]
    split
    · have hyy : y ∈ X.W h (lo - 1) :=
        X.mono_W h (by omega) (X.hodgePiece_le_W h _ hy)
      rw [hl, Submodule.mem_bot] at hyy
      subst y
      rfl
    · exact rfl
  · simp only [mulVec_zero, Pi.zero_apply, mul_zero]
    exact map_zero (wtCoeff w)
  · intro a b ha hb
    simp only [mulVec_add, Pi.add_apply, mul_add]
    simpa only [← map_add, add_zero] using! congrArg₂ (· + ·) ha hb

end VelocityPart

end RSys

end OAI.NumberTheory.Transcendence.Groups
