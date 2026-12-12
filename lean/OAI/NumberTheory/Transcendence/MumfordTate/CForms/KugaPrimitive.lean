module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.Eichler
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Volume

/-!
# Modular forms on open Kuga–Sato, Eichler primitives

The volume form associated to a cusp form, as actual smooth differential
on the open Kuga–Sato variety. On its analytic cover we express this form
using the Eichler primitive (the cusp integral) tensored with flat
coordinates. The primitive satisfies an *affine* deck transformation law,
with discrepancies the cocycles in the Eichler rationality theorem.
-/

@[expose] public section
noncomputable section

open Filter Topology MatrixGroups UpperHalfPlane CongruenceSubgroup

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga

open MixedTate.Elliptic KCover Analytic Form Eichler

/-- Cusp forms, weight `n+2`. -/
abbrev SF (n M : ℕ) := CuspForm (Gamma1 M) ((n : ℤ) + 2)

variable {n M : ℕ}

/-- Cusp form as zero-form on the upper half plane. -/
def cuspFn : SF n M →ₗ[ℂ] Form ℍ where
  toFun f := ofFun f (fun z _ => regAt_upper (ModularFormClass.holo f) z)
  map_add' f g := by
    exact ofFun_add _ _
  map_smul' c f := by
    exact ofFun_smul _ _

/-- The top form, upstairs. Here we omit powers of the Tate period. -/
def topCover : SF n M →ₗ[ℂ] Form (KCover n) where
  toFun f := base n (cuspFn f) * vol n
  map_add' _ _ := by simp [add_mul]
  map_smul' _ _ := by simp

variable (f : SF n M)

lemma cuspFnDeg : (cuspFn f).HasDeg 0 :=
  hasDeg_ofFun (U := ⊤) (fun z _ => regAt_upper (ModularFormClass.holo f) z)

@[simp] lemma value_cuspFn (z) : (cuspFn f).value z = f z :=
  value_ofFun (U := ⊤) (hf := fun z _ => regAt_upper (ModularFormClass.holo f) z)
    (Set.mem_univ z)

lemma topCover_apply : topCover f = base n (cuspFn f) * vol n := rfl

lemma topCoverDeg : (topCover f).HasDeg (n+1) := by
  rw [← zero_add ((n:ℤ)+1)]
  exact (baseDeg (cuspFnDeg f)).mul (volDeg n)

lemma inCoords_topCover (w) :
    inCoords w (topCover f) = f w.1 • inCoords w (vol n) := by
  rw [topCover_apply, inCoords_base_mul (cuspFnDeg f), value_cuspFn]

lemma recover (w) : Ext.eval (coordVec n) (inCoords w (topCover f)) = f w.1 := by
  rw [inCoords_topCover, map_smul, eval_inCoords_vol, smul_eq_mul, mul_one]

lemma topCover_injective : Function.Injective (topCover (n := n) (M := M)) := by
  intro f g h
  apply DFunLike.ext
  intro z
  exact (recover f (z,0)).symm.trans (h ▸ recover g (z,0))

lemma topCover_rescale (a : Fin n → ℝ) :
    rescalePull a (topCover f) = (∏ i, (a i : ℂ)) • topCover f := by
  rw [topCover_apply, map_mul, rescalePull_base, rescalePull_vol, mul_smul_comm]

section Primitive

variable [NeZero M]

lemma deriv_upper_prim (b : Index n) (z : ℍ) :
    HasDerivAt (fun t => prim f b (ofComplex t)) (f z * weight b z) z :=
  (prim_deriv f b z).congr_of_eventuallyEq
    ((eventuallyEq_coe_comp_ofComplex z.im_pos).mono (fun _ ht => congrArg (prim f b) ht))

lemma holAt_upper_prim (b : Index n) (z : ℍ) :
    HolAt (fun w : ℍ => prim f b w) z := by
  refine mdiff_iff_holAt.mp ?_ z
  intro t
  exact UpperHalfPlane.mdifferentiableAt_iff.mpr (deriv_upper_prim f b t).differentiableAt

/-- Primitive as zero-form. -/
def A (b : Index n) : Form ℍ :=
  ofFun (fun z => prim f b z) (fun z _ => (holAt_upper_prim f b z).smoothAt)

lemma ADeg (b) : (A f b).HasDeg 0 := hasDeg_ofFun _

@[simp] lemma value_A (b) (z) : (A f b).value z = prim f b z :=
  value_ofFun (by trivial)

lemma d_A (b) : d (A f b) = cuspFn f * tau b * dz := by
  apply d_upper (ADeg ..) ((cuspFnDeg f).mul (tauDeg b))
  intro z
  simp only [value_mul, value_cuspFn, value_tau, Function.comp_def, value_A]
  exact deriv_upper_prim f b z

lemma topCover_eq : topCover f = total (fun b => d (A f b)) := by
  simp only [d_A, topCover_apply, vol_formula]

@[simp] lemma d_topCover : d (topCover f) = 0 := by
  rw [topCover_eq, ← d_total, d_d]

lemma mobiusPull_A (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 M) (b) :
    mobiusPull γ (A f b) =
      (∑ t, rep γ b t • A f t) + algebraMap ℂ _ (coc f γ b) := by
  refine HasDeg.ext ((ADeg ..).pull _ _)
    ((hasDeg_sum (fun t _ => (ADeg f t).smul (rep γ b t))).add (hasDeg_algebraMap _)) ?_
  intro z hz
  simp only [mobiusPull, pullGlobal, value_add, value_algebraMap _ hz,
    value_sum, value_smul, value_A]
  erw [value_pull (A f b) hz, value_A]
  exact sub_eq_iff_eq_add'.mp (prim_sub f γ ⟨γ, hγ, rfl⟩ b z)

lemma deck_topCover (δ : Deck M n) : δ.actPull (topCover f) = topCover f := by
  rw [topCover_eq]
  apply δ.invariant_total
  intro b
  simpa [rep, mobiusPull, pullGlobal, d_pull] using congrArg d (mobiusPull_A f δ.γ δ.mem b)

end Primitive

/-! ## Descended form -/

section

variable (S : Model M)

lemma exists_peak (g : SF n M) : ∃ a, S.unifPull a = topCover g := by
  have : NeZero M := ⟨by have := S.hM; omega⟩
  exact S.exists_unifPull _ (deck_topCover g)

/-- Volume form on the open Kuga–Sato variety, from a cusp form.
We omit the powers of the Tate period for now. -/
def peak : SF n M →ₗ[ℂ] Form ((S.kuga n).pt Qc) where
  toFun g := (exists_peak S g).choose
  map_add' a b := by
    apply S.unifPull_injective
    rw [map_add S.unifPull, (exists_peak S _).choose_spec, (exists_peak S _).choose_spec,
      (exists_peak S _).choose_spec, map_add]
  map_smul' c a := by
    apply S.unifPull_injective
    rw [RingHom.id_apply, map_smul S.unifPull, (exists_peak S _).choose_spec,
      (exists_peak S _).choose_spec, map_smul]

@[simp] lemma pull_peak (g : SF n M) : S.unifPull (peak S g) = topCover g :=
  (exists_peak S g).choose_spec

lemma peak_injective : Function.Injective (peak (n := n) S) :=
  fun _ _ h => topCover_injective (by rw [← pull_peak S, ← pull_peak S, h])

lemma peak_deg (g : SF n M) : (peak S g).HasDeg (n+1) := by
  rw [← S.deg_unifPull_iff, pull_peak]
  exact topCoverDeg g

@[simp] lemma d_peak (g : SF n M) : d (peak S g) = 0 := by
  have : NeZero M := ⟨by have := S.hM; omega⟩
  apply S.unifPull_injective
  rw [map_zero, show S.unifPull (d (peak S g)) = d (S.unifPull (peak S g)) from (d_pull _).symm,
    pull_peak, d_topCover]

end

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga
