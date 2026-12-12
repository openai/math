module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.Regular

/-!
# Embedding in series
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular
open scoped MatrixGroups

variable {N : ℕ} {f g : ℍ → ℂ}

def widthAlgebra (N : ℕ) [NeZero N] : Subalgebra ℂ (ℍ → ℂ) where
  carrier := {f | Width N f}
  add_mem' := Width.add
  mul_mem' := Width.mul
  algebraMap_mem' := Width.const (NeZero.pos N)

def qSeries (N : ℕ) : (ℍ → ℂ) →ₗ[ℂ] PowerSeries ℂ where
  toFun f := PowerSeries.mk fun n => Q (n/N) f
  map_add' f g := by ext; simp
  map_smul' c f := by ext; simp

theorem coeff_qSeries (N : ℕ) (f) (n : ℕ) :
    (qSeries N f).coeff n = Q (n/N) f :=
  PowerSeries.coeff_mk n (fun i => Q (i/N) f)

theorem Width.qSeries_mul (hf : Width N f) (hg : Width N g) :
    qSeries N (f*g) = qSeries N f * qSeries N g := by
  ext n; simp_rw [PowerSeries.coeff_mul, coeff_qSeries]
  exact hf.Q_mul hg n

theorem Width.qSeries_inj (hf : Width N f) (hg : Width N g) (e : qSeries N f = qSeries N g) :
    f = g := by
  funext z
  have h := hf.hasQ z
  simp_rw [← coeff_qSeries, e, coeff_qSeries] at h
  exact h.unique (hg.hasQ z)

variable (N) [NeZero N]

theorem qSeries_const (x : ℂ) : qSeries N (fun _ => x) = PowerSeries.C x := by
  ext n
  rw [coeff_qSeries, Q_const, PowerSeries.coeff_C]
  simp [NeZero.ne N]

def seriesHom : widthAlgebra N →ₐ[ℂ] PowerSeries ℂ where
  toFun f := qSeries N f
  map_add' _ _ := map_add _ _ _
  map_zero' := map_zero _
  map_mul' x y := Width.qSeries_mul x.property y.property
  map_one' := (qSeries_const N 1).trans (map_one _)
  commutes' x := by rw [PowerSeries.algebraMap_apply]; exact qSeries_const N x

theorem seriesHom_injective : Function.Injective (seriesHom N) :=
  fun x y e => Subtype.ext (Width.qSeries_inj x.property y.property e)

instance : IsDomain (widthAlgebra N) :=
  Function.Injective.isDomain _ (seriesHom_injective N)

end OAI.NumberTheory.Transcendence.Modularity
