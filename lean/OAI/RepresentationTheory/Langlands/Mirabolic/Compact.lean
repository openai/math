module

public import Mathlib.Topology.LocallyConstant.Basic
public import OAI.RepresentationTheory.Langlands.Mirabolic.API
public import OAI.NumberTheory.Langlands.AddCharacter.Whittaker

/-!
# Compact Whittaker functions

`Test ψ n` is c-Ind of the Whittaker character: a space of
smooth functions on GL(n), compactly supported modulo upper unipotent.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology

namespace OAI.RepresentationTheory.Langlands.Mirabolic

open NumberTheory.Langlands

open MGL BZ

variable {K : Type} [NontriviallyNormedField K] {n : ℕ}

def whitUnit (ψ : AddCharacter K) : unip n K →ₜ* ℂˣ where
  toMonoidHom := ψ.whit.toHomUnits
  continuous_toFun := by
    apply Units.isEmbedding_val₀.continuous_iff.mpr
    exact ψ.continuous_whit

variable [LocalFld K] [IsUltrametricDist K]

def psiLine (ψ : AddCharacter K) (n : ℕ) : SmRep (unip n K) :=
  .char (whitUnit ψ)

/-- Compact Whittaker functions. -/
@[instance_reducible]
def Test (ψ : AddCharacter K) (n : ℕ) : SmRep (MGL n K) :=
  (psiLine ψ n).cind (unip n K).subtypeₜ

variable {ψ : AddCharacter K}

/-- Evaluate a test function. -/
def eval (g : MGL n K) : Test ψ n →ₗ[ℂ] ℂ :=
  (psiLine ψ n).evalCind (unip n K).subtypeₜ g

lemma test_ext {f f' : Test ψ n} (h : ∀ g, eval g f = eval g f') : f = f' :=
  (psiLine ψ n).ext_cind (unip n K).subtypeₜ h

lemma eval_mul (f : Test ψ n) {u : MGL n K} (hu : u ∈ unip n K) (g : MGL n K) :
    eval (u*g) f = ψ (simpleSum u) * eval g f :=
  (psiLine ψ n).evalCind_mul (unip n K).subtypeₜ ⟨u,hu⟩ g f

lemma eval_isWhittaker (f : Test ψ n) :
    ψ.IsWhittaker (fun g => eval g f) :=
  fun u => eval_mul f u.2

lemma eval_ρ (f : Test ψ n) (g h : MGL n K) :
    eval g ((Test ψ n).ρ h f) = eval (g*h) f := rfl

lemma eval_smooth (f : Test ψ n) :
    ∀ᶠ k in 𝓝 1, ∀ g, eval (g*k) f = eval g f :=
  (psiLine ψ n).smooth_cind (unip n K).subtypeₜ f

lemma eval_lc (f : Test ψ n) : IsLocallyConstant (fun g => eval g f) := by
  intro s
  refine isOpen_iff_mem_nhds.mpr fun g hg => ?_
  have h : Tendsto (g⁻¹ * ·) (𝓝 g) (𝓝 1) := by
    rw [← inv_mul_cancel g]
    exact (continuous_const.mul continuous_id).tendsto g
  filter_upwards [h.eventually (eval_smooth f)] with y hy
  change eval y f ∈ s
  rwa [← mul_inv_cancel_left g y, hy]

/-- Compact support modulo upper unipotent. -/
def HasSupport (F : MGL n K → ℂ) : Prop :=
  ∃ C : Set (MGL n K), IsCompact C ∧
    ∀ g, F g ≠ 0 → ∃ u : unip n K, ∃ x ∈ C, g = u.1 * x

lemma eval_compact (f : Test ψ n) : HasSupport (fun g => eval g f) :=
  (psiLine ψ n).compact_cind (unip n K).subtypeₜ f

omit [LocalFld K] [IsUltrametricDist K] in
lemma HasSupport.smooth {F : MGL n K → ℂ} (hc : HasSupport F)
    (h : ψ.IsWhittaker F) (hl : IsLocallyConstant F) :
    ∀ᶠ k in 𝓝 1, ∀ g, F (g*k) = F g := by
  obtain ⟨C,hC,hs⟩ := hc
  have e : ∀ᶠ k in 𝓝 1, ∀ x ∈ C, F (x*k) = F x := by
    apply hC.eventually_forall_of_forall_eventually
    intro x _
    have e₁ := continuous_snd.tendsto ((1 : MGL n K),x)
    have e₂ : Tendsto (fun z : MGL n K × MGL n K => z.2*z.1) (𝓝 (1,x)) (𝓝 (x*1)) :=
      (continuous_snd.mul continuous_fst).tendsto (1,x)
    rw [mul_one] at e₂
    filter_upwards [e₁.eventually (hl.eventually_eq x), e₂.eventually (hl.eventually_eq x)]
      with z a b using b.trans a.symm
  have e' : ∀ᶠ k in 𝓝 1, ∀ g, F g ≠ 0 → F (g*k) = F g := by
    filter_upwards [e] with k ek g hg
    obtain ⟨u,x,hx,rfl⟩ := hs g hg
    rw [mul_assoc, h, h, ek x hx]
  have ei := continuous_inv.tendsto (1 : MGL n K)
  rw [inv_one] at ei
  filter_upwards [e', ei.eventually e'] with k a b g
  by_cases hz : F (g*k) = 0
  · exact if hw : F g = 0 then hz.trans hw.symm else a g hw
  · simpa using (b _ hz).symm

def testOf (F : MGL n K → ℂ) (h : ψ.IsWhittaker F)
    (hl : IsLocallyConstant F) (hc : HasSupport F) : Test ψ n :=
  (psiLine ψ n).mkCind (unip n K).subtypeₜ F h (hc.smooth h hl) hc

@[simp]
lemma eval_testOf (F : MGL n K → ℂ) (h : ψ.IsWhittaker F) (hl hc) (g : MGL n K) :
    eval g (testOf F h hl hc) = F g := rfl

end OAI.RepresentationTheory.Langlands.Mirabolic
