module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs
public import OAI.NumberTheory.Transcendence.Arith.Galois
public import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
noncomputable section

open Matrix
open Function (Injective)

namespace OAI.NumberTheory.Transcendence
open Groups Arith.Local

namespace MumfordTate

scoped instance riFact (p : Nat.Primes) : Fact (Nat.Prime p) := ⟨p.2⟩

/-- Slots for the additional operators. -/
inductive RI (K : IntermediateField ℚ ℂ)
  | hod (x : ℂˣ × ℂˣ)
  | et (p : Nat.Primes) (σ : GK K)
  | pad (p : Nat.Primes) (ι : qbar →+* PadicAlgCl p)

/-- Realization system: Betti and de Rham coordinates, comparison `P`,
slots `.hod`, `.et`, `.pad`. -/
abbrev Sys (K : IntermediateField ℚ ℂ) := RSys K (RI K)

/-- Predicate on realization systems over number fields inside ℂ. -/
abbrev GeoPred :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K], RSys.Pred K (RI K)

end MumfordTate

open MumfordTate

namespace Groups.RSys

variable {K L M : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : Sys K n) (Y : Sys K m)

/-- The Galois operator in Betti coordinates (over ℂ via `stdEmb`). -/
def rho (p : Nat.Primes) (σ : GK K) : GL n ℂ :=
  X.T (.et p σ)

/-- p-adic comparison (Betti → de Rham) sent to ℂ by a chosen
period-field embedding undoing ι on the algebraic numbers.
The embedding need not agree on the p-adics with `stdEmb`. -/
def pp (p : Nat.Primes) (ι : qbar →+* PadicAlgCl p) : GL n ℂ :=
  X.P * X.T (.pad p ι)

/-- The p-adic Galois operator. Arbitrary fallback; use with `X.Etale`. -/
def rhoAdic (p : Nat.Primes) (σ : GK K) : GL n ℚ_[p] :=
  Function.invFun (GeneralLinearGroup.map (stdEmb p)) (X.rho p σ)

/-- The étale slots are given by continuous representations over the p-adics. -/
structure Etale : Prop where
  map_one (p) : X.rho p 1 = 1
  map_mul (p) (σ τ) : X.rho p (σ * τ) = X.rho p σ * X.rho p τ
  map_rhoAdic (p : Nat.Primes) (σ) :
    GeneralLinearGroup.map (stdEmb p) (X.rhoAdic p σ) = X.rho p σ
  continuous_rhoAdic (p) : Continuous (X.rhoAdic p)

lemma T_et (p : Nat.Primes) (σ) : X.T (.et p σ) = X.rho p σ := rfl

lemma T_pad (p : Nat.Primes) (ι) :
    X.T (.pad p ι) = X.P⁻¹ * X.pp p ι :=
  (inv_mul_cancel_left ..).symm

/-! ## Base extension -/

end Groups.RSys

namespace MumfordTate

variable {K L : IntermediateField ℚ ℂ}

/-- Index map for base extension. -/
def RI.res (h : K ≤ L) : RI L → RI K
  | .hod x => .hod x
  | .et p σ => .et p (Subgroup.inclusion (GK_antitone h) σ)
  | .pad p ι => .pad p ι

@[simp]
lemma RI.res_hod (h : K ≤ L) (x) : res h (.hod x) = .hod x := rfl

@[simp]
lemma RI.res_et (h : K ≤ L) (p σ) :
    res h (.et p σ) = .et p (Subgroup.inclusion (GK_antitone h) σ) := rfl

@[simp]
lemma RI.res_pad (h : K ≤ L) (p ι) : res h (.pad p ι) = .pad p ι := rfl

end MumfordTate

namespace Groups.RSys

variable {K L M : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : Sys K n) (Y : Sys K m)

/-- Base extension: restrict the Galois representations. -/
def base (h : K ≤ L) : Sys L n :=
  X.restrict L (RI.res h)

@[simp]
lemma base_P (h : K ≤ L) : (X.base h).P = X.P := rfl

@[simp]
lemma base_T (h : K ≤ L) (i) :
    (X.base h).T i = X.T (i.res h) := rfl

@[simp]
lemma base_rho (h : K ≤ L) (p σ) :
    (X.base h).rho p σ = X.rho p (Subgroup.inclusion (GK_antitone h) σ) := rfl

@[simp]
lemma base_pp (h : K ≤ L) (p ι) : (X.base h).pp p ι = X.pp p ι := rfl

@[simp]
lemma base_rhoAdic (h : K ≤ L) (p σ) :
    (X.base h).rhoAdic p σ = X.rhoAdic p (Subgroup.inclusion (GK_antitone h) σ) := rfl

@[simp]
lemma base_refl (h : K ≤ K) : X.base h = X := by
  refine RSys.ext rfl (funext fun i => ?_)
  cases i <;> rfl

@[simp]
lemma base_base (h : K ≤ L) (h' : L ≤ M) :
    (X.base h).base h' = X.base (h.trans h') := by
  refine RSys.ext rfl (funext fun i => ?_)
  cases i <;> rfl

lemma base_trivialSys (h : K ≤ L) :
    (trivialSys K (RI K) n).base h = trivialSys L (RI L) n := rfl

lemma base_unit (h : K ≤ L) :
    (unit K (RI K)).base h = unit L (RI L) := rfl

lemma base_sum (h : K ≤ L) :
    (X.sum Y).base h = (X.base h).sum (Y.base h) := rfl

lemma base_tens (h : K ≤ L) :
    (X.tens Y).base h = (X.base h).tens (Y.base h) := rfl

lemma base_dual (h : K ≤ L) :
    X.dual.base h = (X.base h).dual := rfl

lemma base_eval (e : TensorExpr) (h : K ≤ L) :
    (X.eval e).base h = (X.base h).eval e := rfl

lemma base_reindex (e : n ≃ m) (h : K ≤ L) :
    (X.reindex e).base h = (X.base h).reindex e := rfl

lemma base_changeFrames (b d) (h : K ≤ L) :
    (X.changeFrames b d).base h = (X.base h).changeFrames b d := rfl

/-! ## Compatibility with operations -/

@[simp]
lemma trivialSys_rho (p σ) :
    (trivialSys K (RI K) n).rho p σ = 1 := rfl

@[simp]
lemma unit_rho (p σ) :
    (unit K (RI K)).rho p σ = 1 := rfl

@[simp]
lemma sum_rho (p σ) :
    (X.sum Y).rho p σ = glSum (X.rho p σ, Y.rho p σ) := rfl

@[simp]
lemma tens_rho (p σ) :
    (X.tens Y).rho p σ = glTens (X.rho p σ, Y.rho p σ) := rfl

@[simp]
lemma dual_rho (p σ) :
    X.dual.rho p σ = glDual (X.rho p σ) := rfl

@[simp]
lemma eval_rho (e : TensorExpr) (p σ) :
    (X.eval e).rho p σ = e.eval (X.rho p σ) := rfl

@[simp]
lemma reindex_rho (e : n ≃ m) (p σ) :
    (X.reindex e).rho p σ = glReindex e (X.rho p σ) := rfl

@[simp]
lemma changeFrames_rho (b d) (p σ) :
    (X.changeFrames b d).rho p σ = b * (X.rho p σ) * b⁻¹ := rfl

@[simp]
lemma trivialSys_pp (p ι) :
    (trivialSys K (RI K) n).pp p ι = 1 :=
  one_mul _

@[simp]
lemma unit_pp (p ι) :
    (unit K (RI K)).pp p ι = 1 :=
  one_mul _

@[simp]
lemma sum_pp (p ι) :
    (X.sum Y).pp p ι = glSum (X.pp p ι, Y.pp p ι) :=
  (map_mul glSum (X.P, Y.P) (X.T _, Y.T _)).symm

@[simp]
lemma tens_pp (p ι) :
    (X.tens Y).pp p ι = glTens (X.pp p ι, Y.pp p ι) :=
  (map_mul glTens (X.P, Y.P) (X.T _, Y.T _)).symm

@[simp]
lemma dual_pp (p ι) :
    X.dual.pp p ι = glDual (X.pp p ι) :=
  (map_mul glDual X.P (X.T _)).symm

@[simp]
lemma eval_pp (e : TensorExpr) (p ι) :
    (X.eval e).pp p ι = e.eval (X.pp p ι) :=
  (map_mul e.eval X.P (X.T _)).symm

@[simp]
lemma reindex_pp (e : n ≃ m) (p ι) :
    (X.reindex e).pp p ι = glReindex e (X.pp p ι) :=
  (map_mul (glReindex e) X.P (X.T _)).symm

@[simp]
lemma changeFrames_pp (b d) (p ι) :
    (X.changeFrames b d).pp p ι = d * (X.pp p ι) * b⁻¹ := by
  simp only [pp, changeFrames_P, changeFrames_T, mul_assoc, inv_mul_cancel_left]

lemma pp_comm_iff (f : Matrix m n ℂ) (p ι) :
    f * (X.T (.pad p ι)).val = (Y.T (.pad p ι)).val * f ↔
    (X.dR Y f) * (X.pp p ι).val = (Y.pp p ι).val * f := by
  have he {a b : Matrix m n ℂ} : a = b ↔ Y.P.val * a = Y.P.val * b := by
    refine ⟨congrArg _, fun h => ?_⟩
    simpa only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] using
      congrArg ((Y.P⁻¹).val * ·) h
  rw [he, pp, pp, dR, Units.val_mul, Units.val_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (X.P⁻¹).val, Units.inv_mul, Matrix.one_mul]

lemma isHom_sys_iff (f : Matrix m n ℂ) :
    X.IsHom Y f ↔ IsRationalPoint ℚ f ∧ IsRationalPoint K (X.dR Y f) ∧
    (∀ x, f * (X.T (.hod x)).val = (Y.T (.hod x)).val * f) ∧
    (∀ p σ, f * (X.rho p σ).val = (Y.rho p σ).val * f) ∧
    (∀ p ι, (X.dR Y f) * (X.pp p ι).val = (Y.pp p ι).val * f) := by
  simp_rw [← pp_comm_iff]
  constructor
  · exact fun h => ⟨h.rat, h.rat_dR, fun _ => h.comm _, fun _ _ => h.comm _,
      fun _ _ => h.comm _⟩
  · rintro ⟨a, b, c, d, e⟩
    exact ⟨a, b, fun | .hod x => c x | .et p σ => d p σ | .pad p ι => e p ι⟩

lemma IsHom.rho_comm {X : Sys K n} {Y : Sys K m} {f : Matrix m n ℂ}
    (h : X.IsHom Y f) (p σ) :
    f * (X.rho p σ).val = (Y.rho p σ).val * f :=
  h.comm _

lemma IsHom.pp_comm {X : Sys K n} {Y : Sys K m} {f : Matrix m n ℂ}
    (h : X.IsHom Y f) (p ι) :
    (X.dR Y f) * (X.pp p ι).val = (Y.pp p ι).val * f :=
  (pp_comm_iff ..).mp (h.comm _)

lemma rho_mem_group (p σ) : X.rho p σ ∈ X.group :=
  X.T_mem_group _

lemma pp_mem_torsor (p ι) : X.pp p ι ∈ X.torsor :=
  (X.P_mul_mem_torsor _).mpr (X.T_mem_group _)

/-! ## Galois actions -/

lemma stdEmb_gl_injective (p : Nat.Primes) :
    Injective (GeneralLinearGroup.map (n := n) (stdEmb p)) := by
  exact Units.map_injective (Matrix.map_injective (stdEmb p).injective)

lemma rhoAdic_eq_of_map {p : Nat.Primes} {σ} {g : GL n ℚ_[p]}
    (h : GeneralLinearGroup.map (stdEmb p) g = X.rho p σ) :
    X.rhoAdic p σ = g := by
  rw [rhoAdic, ← h]
  exact Function.leftInverse_invFun (stdEmb_gl_injective p) g

variable {X Y}

theorem Etale.mk' (hone : ∀ p, X.rho p 1 = 1)
    (hmul : ∀ p σ τ, X.rho p (σ * τ) = X.rho p σ * X.rho p τ)
    (h : ∀ p : Nat.Primes, ∃ f : GK K → GL n ℚ_[p], Continuous f ∧
      ∀ σ, GeneralLinearGroup.map (stdEmb p) (f σ) = X.rho p σ) :
    X.Etale := by
  choose f hc hf using h
  have eq (p) : X.rhoAdic p = f p := funext fun σ => X.rhoAdic_eq_of_map (hf p σ)
  exact ⟨hone, hmul, fun p σ => eq p ▸ hf p σ, fun p => eq p ▸ hc p⟩

namespace Etale

/-- Galois action over ℂ. -/
def rhoHom (h : X.Etale) (p : Nat.Primes) : GK K →* GL n ℂ where
  toFun := X.rho p
  map_one' := h.map_one _
  map_mul' := h.map_mul _

lemma rhoHom_apply (h : X.Etale) (p σ) : h.rhoHom p σ = X.rho p σ := rfl

lemma rhoAdic_one (h : X.Etale) (p) : X.rhoAdic p 1 = 1 :=
  X.rhoAdic_eq_of_map (by rw [_root_.map_one, h.map_one])

lemma rhoAdic_mul (h : X.Etale) (p σ τ) :
    X.rhoAdic p (σ * τ) = X.rhoAdic p σ * X.rhoAdic p τ :=
  X.rhoAdic_eq_of_map (by rw [_root_.map_mul, h.map_mul, h.map_rhoAdic, h.map_rhoAdic])

/-- Galois action over the p-adics. -/
def rhoAdicHom (h : X.Etale) (p : Nat.Primes) : GK K →ₜ* GL n ℚ_[p] where
  toFun := X.rhoAdic p
  map_one' := h.rhoAdic_one _
  map_mul' := h.rhoAdic_mul _
  continuous_toFun := h.continuous_rhoAdic _

lemma rhoAdicHom_apply (h : X.Etale) (p σ) : h.rhoAdicHom p σ = X.rhoAdic p σ := rfl

lemma base (h : X.Etale) (hKL : K ≤ L) : (X.base hKL).Etale where
  map_one p := h.map_one p
  map_mul p σ τ := by rw [base_rho, base_rho, base_rho, _root_.map_mul, h.map_mul]
  map_rhoAdic p _ := h.map_rhoAdic p _
  continuous_rhoAdic p :=
    (h.continuous_rhoAdic p).comp (continuous_subtype_val.subtype_mk _)

end Etale

lemma etale_iff :
    X.Etale ↔ ∀ p : Nat.Primes, ∃ f : GK K →ₜ* GL n ℚ_[p],
      ∀ σ, GeneralLinearGroup.map (stdEmb p) (f σ) = X.rho p σ := by
  refine ⟨fun h p => ⟨h.rhoAdicHom p, h.map_rhoAdic p⟩, fun h => ?_⟩
  choose f hf using h
  refine Etale.mk' ?_ ?_ (fun p => ⟨f p, (f p).continuous, hf p⟩)
  · intro p
    rw [← hf, map_one, map_one]
  · intro p σ τ
    rw [← hf, map_mul, map_mul, hf, hf]

lemma sys_ext {Y : Sys K n}
    (P : X.P = Y.P)
    (hod : ∀ x, X.T (.hod x) = Y.T (.hod x))
    (et : ∀ p σ, X.rho p σ = Y.rho p σ)
    (pad : ∀ p ι, X.pp p ι = Y.pp p ι) :
    X = Y := by
  refine RSys.ext P (funext ?_)
  rintro (_|_|_)
  · exact hod _
  · exact et _ _
  · rw [T_pad, T_pad, P, pad]

end Groups.RSys
end OAI.NumberTheory.Transcendence
