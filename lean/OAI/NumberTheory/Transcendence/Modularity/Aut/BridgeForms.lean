module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmDefs
public import OAI.NumberTheory.Transcendence.Modularity.Aut.NF
public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeQ
public import OAI.NumberTheory.Transcendence.Modularity.Aut.GAd


@[expose] public section
noncomputable section

open Matrix UpperHalfPlane ModularForm
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.Modularity
open MixedTate.Modular

/-- Adjugation. -/
def adj (g : G) : G where
  val := g.val.adjugate
  inv := g⁻¹.val.adjugate
  val_inv := by rw [← adjugate_mul_distrib, ← Units.val_mul, inv_mul_cancel, Units.val_one, adjugate_one]
  inv_val := by rw [← adjugate_mul_distrib, ← Units.val_mul, mul_inv_cancel, Units.val_one, adjugate_one]

theorem val_adj (g : G) : (adj g).val = g.val.adjugate := rfl

@[simp] theorem adj_det (g : G) : (adj g).det = g.det := by
  ext; change g.val.adjugate.det = g.val.det
  simp [det_adjugate]

theorem adj_pos {g : G} (h : 0 < g.det.val) : 0 < (adj g).det.val := by rwa [adj_det]

@[simp] theorem adj_mul (g h : G) : adj (g*h) = adj h * adj g :=
  Units.ext (adjugate_mul_distrib ..)

@[simp] theorem adj_one : adj 1 = 1 := Units.ext (adjugate_one ..)

@[simp] theorem adj_inv (g : G) : adj (g⁻¹) = (adj g)⁻¹ := Units.ext rfl

@[simp] theorem adj_adj (g : G) : adj (adj g) = g := by
  apply Units.ext
  rw [val_adj,val_adj,adjugate_adjugate _ (by simp)]
  simp

theorem adj_self (g : G) : adj g * g = Zmat g.det.val := by
  apply Units.ext
  rw [Units.val_mul,val_adj,adjugate_mul,val_Z g.det.ne_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem adj_qsl (γ : SL(2,ℤ)) : adj (qsl γ) = qsl (γ⁻¹) := by
  rw [map_inv]
  apply mul_right_cancel (b := qsl γ)
  rw [adj_self, qsl_det, inv_mul_cancel]
  apply Units.ext
  rw [val_Z one_ne_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem slash_adj_apply {g : G} (hg : 0 < g.det.val) (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[k] adj g) (toReal g • z) =
      (g.det.val:ℂ)⁻¹ * denom (toReal g) z ^ k * f z := by
  have e := rat_slash_apply hg k (f ∣[k] adj g) z
  rw [← SlashAction.slash_mul, adj_self, slash_Z hg.ne', Pi.smul_apply, smul_eq_mul] at e
  have d : (g.det.val:ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have j := denom_ne_zero (toReal g) z
  apply mul_right_cancel₀ (zpow_ne_zero (k-1) d)
  apply mul_right_cancel₀ (zpow_ne_zero (-k) j)
  rw [← e, show k-2 = (k-1) + (-1) from by omega, zpow_add₀ d, zpow_neg, zpow_one, zpow_neg]
  field_simp

theorem GLQr.real_eq_toReal (γ : GLQr) : GLQr.real γ = toReal γ.val := by
  ext; rw [GLQr.real_entry, toReal_apply]

theorem GLQr.sl_qsl (γ : SL(2,ℤ)) : (GLQr.sl γ).val = qsl γ := by
  ext; rw [GLQr.sl_entry, qsl_apply]

structure A.IsForm (k : ℕ) (f : GLAd → ℍ → ℂ) : Prop where
  isGlobal : ∀ g, Global k (f g)
  slash : ∀ (γ : GLQr) g, f (GLQr.ad γ * g) = f g ∣[(k:ℤ)] adj γ.val
  smooth : IsLocallyConstant f

/-- Adelic holomorphic cusp forms of weight k. -/
def A (k : ℕ) : Submodule ℂ (GLAd → ℍ → ℂ) where
  carrier := {f | A.IsForm k f}
  zero_mem' := ⟨fun _ => Global.zero, fun _ _ => (SlashAction.zero_slash ..).symm, .const _⟩
  add_mem' := by
    intro f g hf hg
    change A.IsForm _ _ at hf hg
    exact ⟨fun _ => (hf.isGlobal _).add (hg.isGlobal _), fun γ x => by
      rw [Pi.add_apply, Pi.add_apply, hf.slash, hg.slash, SlashAction.add_slash],
      hf.smooth.add hg.smooth⟩
  smul_mem' := by
    intro c f hf
    change A.IsForm _ _ at hf
    exact ⟨fun _ => (hf.isGlobal _).smul _, fun γ x => by
      rw [Pi.smul_apply, Pi.smul_apply, hf.slash, rat_smul_slash (adj_pos γ.property)],
      hf.smooth.comp (c • ·)⟩

namespace A

variable {k : ℕ}

theorem mem {f} : f ∈ A k ↔ IsForm k f := Iff.rfl

theorem form (f : A k) : IsForm k f.val := f.property

theorem IsForm.slash_at {f} (hf : IsForm k f) (γ : GLQr) (g : GLAd) (z : ℍ) :
    f (GLQr.ad γ * g) (GLQr.real γ • z) =
      (γ.val.det.val:ℂ)⁻¹ * denom (GLQr.real γ) z ^ k * f g z := by
  rw [hf.slash, GLQr.real_eq_toReal]
  exact (slash_adj_apply γ.property k (f g) z).trans (by rw [zpow_natCast])

theorem IsForm.slash_sl {f} (hf : IsForm k f) (γ : SL(2,ℤ)) (g : GLAd) :
    f (GLQr.ad (GLQr.sl γ) * g) = f g ∣[(k:ℤ)] γ⁻¹ := by
  rw [hf.slash, GLQr.sl_qsl, adj_qsl, slash_qsl]

theorem IsForm.translate {f} (hf : IsForm k f) (g : GLAd) : IsForm k (fun x => f (x*g)) :=
  ⟨fun _ => hf.isGlobal _, fun γ x => by rw [mul_assoc, hf.slash],
    hf.smooth.comp_continuous (continuous_id.mul continuous_const)⟩

def action (k : ℕ) : Representation ℂ GLAd (A k) where
  toFun g :=
    { toFun := fun f => ⟨fun x => f.val (x*g), (form f).translate g⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun x => congrArg f.val (mul_one x))
  map_mul' g h := LinearMap.ext fun f =>
    Subtype.ext (funext fun x => congrArg f.val (mul_assoc x g h).symm)

/-- Left representation on cusp forms by right translation. -/
abbrev rep (k : ℕ) : Rep ℂ GLAd := .of (action k)

theorem val_ρ (g : GLAd) (f : rep k) (x : GLAd) :
    ((rep k).ρ g f).val x = f.val (x*g) := rfl

def ev (k : ℕ) (g : GLAd) : rep k →ₗ[ℂ] (ℍ → ℂ) := LinearMap.proj g ∘ₗ (A k).subtype

/-- Whittaker functional. -/
def W (k : ℕ) : rep k →ₗ[ℂ] ℂ := Q 1 ∘ₗ ev k 1

theorem W_apply (f : rep k) : W k f = Q 1 (f.val 1) := rfl

theorem W_ρ (f : rep k) (g : GLAd) : W k ((rep k).ρ g f) = Q 1 (f.val g) := by
  rw [W_apply, val_ρ, one_mul]

end A

end OAI.NumberTheory.Transcendence.Modularity

open Nat (Primes)

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Newform

open Modularity

variable {m : ℕ} (f : Newform m)

/-- Adelization, characterized by level invariance and evaluation at one. -/
def vec : A.rep (m+2) :=
  Classical.epsilon fun v => v ∈ (A.rep (m+2)).Fixed (GLAd.K1 f.level) ∧ v.val 1 = f

/-- Subrepresentation generated by a newform. -/
def space : Subrepresentation (A.rep (m+2)).ρ where
  toSubmodule := Submodule.span ℂ (Set.range fun g => (A.rep _).ρ g f.vec)
  apply_mem_toSubmodule g := by
    change Submodule.span _ _ ≤ (Submodule.span _ _).comap _
    rw [Submodule.span_le]
    rintro _ ⟨h,rfl⟩
    exact Submodule.subset_span ⟨g*h, by beta_reduce; rw [map_mul]; rfl⟩

theorem vec_mem : f.vec ∈ f.space :=
  Submodule.subset_span ⟨1, by beta_reduce; rw [map_one]; rfl⟩

theorem space_le {V : Subrepresentation (A.rep (m+2)).ρ} (h : f.vec ∈ V) :
    f.space ≤ V := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact V.apply_mem_toSubmodule g h

/-- The global representation associated to a newform. -/
def gl : Rep ℂ GLAd := .of f.space.toRepresentation

/-- The local representation (well-defined up to isomorphism). -/
def loc (q : Primes) : Rep ℂ (GLq q) := f.gl.factor (GLAd.single q)

/-- Inclusion. -/
def incl : f.gl.Hom' (A.rep (m+2)) := ⟨f.space.toSubmodule.subtype, fun _ => rfl⟩

theorem incl_injective : Function.Injective f.incl := Subtype.val_injective

def glVec : f.gl := ⟨f.vec, f.vec_mem⟩

theorem incl_glVec : f.incl f.glVec = f.vec := rfl

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Newform
