module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.Regular
import OAI.NumberTheory.Transcendence.Exponential.ME.Ramanujan

/-!
# Quasimodular triangularization

Used in both classical and adelic settings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular Derivative EisensteinSeries
open scoped MatrixGroups

theorem Width.sub {N : ℕ} {f g} (hf : Width N f) (hg : Width N g) : Width N (f-g) := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))

theorem Regular.sub {f g} (hf : Regular f) (hg : Regular g) : Regular (f-g) :=
  regularAlgebra.sub_mem hf hg

theorem Width.pow {N : ℕ} {f} (hf : Width N f) (i : ℕ) : Width N (f^i) := by
  induction i with
  | zero => rw [pow_zero]; exact .const hf.pos 1
  | succ i ih => rw [pow_succ]; exact ih.mul hf

theorem Regular.pow {f} (hf : Regular f) (i : ℕ) : Regular (f^i) :=
  regularAlgebra.pow_mem hf _

namespace Classicality

/-- Multiplication by E₂. -/
def timesE : Module.End ℂ (ℍ → ℂ) := LinearMap.mulLeft _ E2

theorem timesE_pow (i : ℕ) (f) : (timesE^i) f = E2^i * f := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih, mul_assoc]; rfl

theorem width_E2 : Width 1 E2 :=
  ⟨one_pos, _, by simpa [HasQ, Exponential.ME.Modular.qmap] using Exponential.ME.Modular.sum_E2⟩

theorem regular_E2 : Regular E2 := width_E2.regular

theorem serre_w (k : ℕ) (f) :
    serreDerivative k f = D f - ((k:ℂ)/12) • timesE f := by
  funext z
  change _ = D f z - (k/12 : ℂ) * (E2 z * f z)
  rw [serreDerivative_apply, div_eq_mul_inv, mul_assoc]

theorem _root_.OAI.NumberTheory.Transcendence.Modularity.Regular.serre {f} (hf : Regular f) (k : ℕ) :
    Regular (serreDerivative k f) := by
  rw [serre_w]
  exact hf.derivative.sub ((regular_E2.mul hf).smul _)

def step (k i : ℕ) : ℂ := ((k:ℂ) + i) / 12

def rising (k i : ℕ) : ℂ := ∏ j ∈ Finset.range i, step k j

theorem rising_ne {k : ℕ} (hk : 0 < k) (i : ℕ) : rising k i ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  unfold step
  exact div_ne_zero (by exact_mod_cast show k+j ≠ 0 by omega) (by norm_num)

theorem diffOp_E {f} (hf : Regular f) (k i : ℕ) :
    diffOp ((timesE^i) f) - step k i • (timesE^(i+1)) f =
      (timesE^i) (serreDerivative k f) -
        ((i:ℂ)/12) • (timesE^(i-1)) (⇑E₄ * f) := by
  simp_rw [timesE_pow]
  have h := regular_E2.pow i
  rw [(h.mul hf).diffOp_eq, normalizedDerivOfComplex_mul _ _ h.holo hf.holo,
    normalizedDerivOfComplex_pow _ _ regular_E2.holo]
  funext z
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply,
    Pi.natCast_apply, smul_eq_mul, Exponential.ME.Modular.diff_E2, serreDerivative_apply, step]
  cases i <;> simp <;> ring

variable {F : Type*} [AddCommGroup F] [Module ℂ F]
variable (V : ℕ → Submodule ℂ F)

/-- Layer of weight `w`, depth less than `n`, with raising operator `E`. -/
def layer (E : Module.End ℂ F) (w n : ℕ) : Submodule ℂ F :=
  ⨆ k, ⨆ i < n, ⨆ (_ : k+2*i = w), (V k).map (E^i)

variable {V} {E d : Module.End ℂ F} {k w n : ℕ} {f : F}

theorem layer_le {U : Submodule ℂ F}
    (h : ∀ k i, i < n → k+2*i = w → ∀ f ∈ V k, (E^i) f ∈ U) :
    layer V E w n ≤ U :=
  iSup_le fun k => iSup_le fun i => iSup_le fun hi => iSup_le fun hw =>
    Submodule.map_le_iff_le_comap.mpr fun f hf => h k i hi hw f hf

theorem mem_layer {i : ℕ} (hf : f ∈ V k) (hw : k+2*i = w) (hi : i < n) :
    (E^i) f ∈ layer V E w n :=
  (le_iSup_of_le k (le_iSup_of_le i (le_iSup_of_le hi (le_iSup_of_le hw le_rfl))) :
    (V k).map (E^i) ≤ layer V E w n) ⟨_, hf, rfl⟩

theorem layer_mono {m : ℕ} (h : n ≤ m) : layer V E w n ≤ layer V E w m :=
  layer_le fun _ _ hi hw _ hf => mem_layer hf hw (hi.trans_le h)

def Triangle (V : ℕ → Submodule ℂ F) (E d : Module.End ℂ F) : Prop :=
  ∀ (k i : ℕ) (f), f ∈ V k →
    d ((E^i) f) - step k i • (E^(i+1)) f ∈ layer V E (k + 2*i + 2) (i+1)

namespace Triangle

/-- A family of evaluations realizing E by multiplication by E₂
and d by q-derivative, closed under Serre derivatives and E₄. -/
theorem mk {X : Type*} (ev : X → F →ₗ[ℂ] (ℍ → ℂ))
    (ext : ∀ f g, (∀ x, ev x f = ev x g) → f = g)
    (evE : ∀ x f, ev x (E f) = timesE (ev x f))
    (evd : ∀ x f, ev x (d f) = diffOp (ev x f))
    (reg : ∀ k f, f ∈ V k → ∀ x, Regular (ev x f))
    (serre : ∀ k f, f ∈ V k →
      ∃ g ∈ V (k+2), ∀ x, ev x g = serreDerivative k (ev x f))
    (e4 : ∀ k f, f ∈ V k →
      ∃ g ∈ V (k+4), ∀ x, ev x g = ⇑E₄ * ev x f) :
    Triangle V E d := by
  have ep (x i f) : ev x ((E^i) f) = (timesE^i) (ev x f) := by
    induction (i : ℕ) with
    | zero => simp
    | succ i ih => rw [pow_succ', Module.End.mul_apply, evE, ih, pow_succ']; rfl
  intro k i f hf
  obtain ⟨u,hu,eu⟩ := serre k f hf
  obtain ⟨v,hv,ev'⟩ := e4 k f hf
  rw [show d ((E^i) f) - step k i • (E^(i+1)) f =
      (E^i) u - ((i:ℂ)/12) • (E^(i-1)) v from ext _ _ fun x => by
        rw [map_sub, map_sub, map_smul, map_smul, evd, ep, ep, ep, ep, eu, ev',
          diffOp_E (reg k f hf x)]]
  refine Submodule.sub_mem _ (mem_layer hu (by omega) (by omega)) ?_
  by_cases h : i = 0
  · simp [h]
  exact Submodule.smul_mem _ _ (mem_layer hv (by omega) (by omega))

theorem d_layer (h : Triangle V E d) (hf : f ∈ layer V E w n) :
    d f ∈ layer V E (w + 2) (n+1) := by
  suffices layer V E w n ≤ (layer V E (w+2) (n+1)).comap d from this hf
  apply layer_le
  rintro k i hi rfl g hg
  rw [Submodule.mem_comap]
  exact ((Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _
    (mem_layer hg (by omega) (by omega)))).mp (layer_mono (by omega) (h k i g hg)))

theorem power (h : Triangle V E d) (hf : f ∈ V k) (i : ℕ) :
    (d^i) f - rising k i • (E^i) f ∈ layer V E (k+2*i) i := by
  induction i with
  | zero => simp [rising]
  | succ i ih =>
    rw [Nat.mul_succ, ← add_assoc, pow_succ', Module.End.mul_apply, rising,
      Finset.prod_range_succ, ← rising, mul_smul]
    have a := h.d_layer ih
    rw [map_sub, map_smul] at a
    have b := Submodule.smul_mem _ (rising k i) (h k i f hf)
    rw [smul_sub] at b
    simpa using Submodule.add_mem _ a b

theorem le (h : Triangle V E d) : layer V d w n ≤ layer V E w n := by
  apply layer_le
  rintro k i hi rfl g hg
  exact (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ (mem_layer hg rfl hi))).mp
    (layer_mono hi.le (h.power hg i))

theorem eq (h : Triangle V E d) (h₀ : V 0 = ⊥) : layer V d w n = layer V E w n := by
  refine h.le.antisymm ?_
  induction n with
  | zero => exact layer_le (by simp)
  | succ n ih =>
    apply layer_le
    rintro k i hi rfl g hg
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · rw [h₀, Submodule.mem_bot] at hg
      simp [hg]
    exact (Submodule.smul_mem_iff _ (rising_ne hk i)).mp
      ((Submodule.sub_mem_iff_right _ (mem_layer hg rfl hi)).mp (layer_mono (by omega)
        (ih (layer_mono (by omega) (h.power hg i)))))

end Triangle
end Classicality
end OAI.NumberTheory.Transcendence.Modularity
