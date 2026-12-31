module

public import OAI.NumberTheory.Langlands.MGL.TW.Diagonal
import OAI.NumberTheory.Langlands.MaxKBlocks
import OAI.NumberTheory.Langlands.MGL.BasicMap
import OAI.NumberTheory.Langlands.MGL.Diagram
import OAI.NumberTheory.Langlands.Tilde

/-!
# Good Whittaker functions and theta series estimates

Restricted tensor products of Whittaker functions with local decay
satisfy the global weight bound; so does tilde.
Bundling the theta series convergence results.
-/

public section
namespace OAI.NumberTheory.Langlands.MGL.TW
open Filter

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

theorem R_rev (a : Fin n → Idele F) :
    ratiosGlobal (fun i => (a i.rev)⁻¹) = ratiosGlobal a := by
  unfold ratiosGlobal
  refine finprod_congr fun v => ?_
  simpa using ratios_rev_inv (fun i => a i v)

theorem D_rev (a : Fin n → Idele F) :
    diagWeightGlobal (fun i => (a i.rev)⁻¹) = diagWeightGlobal a := by
  unfold diagWeightGlobal
  refine finprod_congr fun v => ?_
  let b i := a i v
  simpa [b] using show diagWeight (fun i => (b i.rev)⁻¹) = diagWeight b from
     (diagWeight_inv _).trans (diagWeight_rev b)

theorem contra_k (k : adelK n F) :
    long n (Adele F) * contragredient k.val ∈ adelK n F := by
  refine mem_adelK.mpr fun v => ?_
  have el : eval v (long n (Adele F)) = long n v.Comp := eval_weyl _ _
  have ec : eval v (contragredient k.val) = contragredient (eval v k.val) :=
    map_contragredient (Adele.eval v).toRingHom _
  rw [map_mul,el,ec]
  exact (maxK _ _).mul_mem long_mem_maxK
    (contragredient_mem_maxK (mem_adelK.mp k.property v))

theorem tilde {ψ : AddCharacter (Adele F)} {W : G → ℂ} (h : IsGoodWhittaker ψ W) :
    IsGoodWhittaker ψ⁻¹ (RS.tilde W) := by
  refine ⟨h.continuous.comp (continuous_const.mul continuous_contragredient),
    h.whittaker.tilde, ?_⟩
  obtain ⟨d,hd⟩ := h.decay
  refine ⟨d,fun J => ?_⟩
  obtain ⟨_,hc,hc'⟩ := hd J
  refine ⟨_,hc,fun a k => ?_⟩
  have hb := hc' (fun i => (a i.rev)⁻¹) ⟨_,contra_k k⟩
  rw [R_rev,D_rev] at hb
  rw [RS.tilde,map_mul, ← mul_assoc,long_mul_contragredient,diagram_diag,mul_assoc]
  exact hb

section Tensor

theorem mono_local {K : Type} [NontriviallyNormedField K] [LocalFld K]
    {W : MGL n K → ℂ} {d d' J : ℕ} {c c' : ℝ}
    (h : LocalDecayEstimate W d J c) (hd : d ≤ d') (hc : c ≤ c') (hc' : 0 ≤ c') :
    LocalDecayEstimate W d' J c' :=
  fun a k => (h a k).trans (mul_le_mul hc
    (pow_le_pow_right₀ (one_le_diagWeight a) hd)
    (pow_nonneg (diagWeight_pos _).le _) hc')

variable (w : ∀ v : Place F, MGL n v.Comp → ℂ)

theorem common (h : ∀ v, LocalDecay (w v))
    (h' : ∃ d, ∀ᶠ v in cofinite, ∀ J, LocalDecayEstimate (w v) d J 1) :
    ∃ d, ∀ J, ∃ c : Place F → ℝ, (∀ᶠ v in cofinite, c v = 1) ∧
      (∀ v, 1 ≤ c v) ∧ ∀ v, LocalDecayEstimate (w v) d J (c v) := by
  classical
  obtain ⟨d,hd⟩ := h'
  let ok (v : Place F) := ∀ J, LocalDecayEstimate (w v) d J 1
  have hfin : Set.Finite {v | ¬ ok v} := hd
  choose deg hdeg using h
  obtain ⟨e,he⟩ := (hfin.image deg).bddAbove
  refine ⟨max d e,fun J => ?_⟩
  choose c _hc hc' using fun v => hdeg v J
  let C v := if ok v then 1 else max 1 (c v)
  have hc v : 1 ≤ C v := by unfold C; split <;> simp
  refine ⟨C,hd.mono (fun v hv => ite_eq_left hv),hc,fun v => ?_⟩
  unfold C
  split
  · rename_i hv
    exact mono_local (hv J) (le_max_left ..) le_rfl zero_le_one
  · rename_i hv
    exact mono_local (hc' v) ((he (Set.mem_image_of_mem deg hv)).trans (le_max_right ..))
      (le_max_right ..) (zero_le_one.trans (le_max_left ..))

variable (hw : ∀ᶠ v : Place F in cofinite, ∀ k ∈ maxK n v.Comp, w v k = 1)
include hw

theorem product_W (g : G) :
    HasProd (fun v => ‖w v (eval v g)‖) ‖∏ᶠ v, w v (eval v g)‖ := by
  have h : ∀ᶠ v in cofinite, w v (eval v g) = 1 := by
    filter_upwards [hw,eventually_maxK g] with v hv hg using hv _ hg
  exact (product_finite h).map (normHom : ℂ →*₀ ℝ) continuous_norm

theorem tensor (h : ∀ v, LocalDecay (w v))
    (h' : ∃ d, ∀ᶠ v in cofinite, ∀ J, LocalDecayEstimate (w v) d J 1) (z : ℂ) :
    GlobalDecay (fun g => z * ∏ᶠ v, w v (eval v g)) := by
  obtain ⟨d,hd⟩ := common w h h'
  refine ⟨d,fun J => ?_⟩
  obtain ⟨c,hc,hc',hw'⟩ := hd J
  have hc0 : 0 < ∏ᶠ v, c v := zero_lt_one.trans_le (one_le_finprod hc')
  have hz : 0 < max 1 ‖z‖ := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨_,mul_pos hz hc0,fun a k => ?_⟩
  rw [norm_mul,mul_assoc,mul_assoc]
  refine mul_le_mul (le_max_right ..) ?_
    (mul_nonneg (norm_nonneg _) (pow_nonneg (R_pos _).le _)) hz.le
  refine product_mono ((product_W w hw _).mul ((product_R a).pow J))
    ((product_finite hc).mul ((product_D a).pow d)) (fun v => ?_)
  refine ⟨mul_nonneg (norm_nonneg _) (pow_nonneg (ratios_pos _).le _), ?_⟩
  rw [map_mul,eval_diag]
  exact hw' v _ ⟨_,mem_adelK.mp k.property v⟩

end Tensor

variable [Geometry F] [HaveUnipotentDHaar F]

theorem equal {ψ : AddCharacter (Adele F)} {W : G → ℂ} (h : IsGoodWhittaker ψ W)
    (d : ℕ) :
    ∃ B : ℝ, ∀ s ≥ B, ∀ Φ, Adele.Rapid Φ → ∃ C, 0 < C ∧
      NCompactBound (fun g => W g * Φ (lastRow g)) ∧
      ∀ g, qheight g ^ d * thetaAbs W Φ g * detNorm g ^ s ≤ C := by
  simpa only [forall_const] using uniform (FamilyDecay.unit h.decay)
    (fun _ => h.whittaker) d

variable (F)

theorem main : HaveTheta F where
  decay_of_local := tensor
  tilde := tilde
  equal _ _ _ h _ hc hΦ :=
    seed (h.continuous.mul (hc.comp continuous_lastRow))
      (whit_eq h.whittaker _) (diag_single h.decay hΦ)
  adj _ _ _ h := adj h
  equal_compact _ _ _ h Φ hΦ := by
    obtain ⟨B,hB⟩ := equal h 0
    obtain ⟨_,_,hy,_⟩ := hB B le_rfl Φ hΦ
    exact hy
  theta_decay _ _ _ h d := by
    obtain ⟨B,hB⟩ := equal h d
    refine ⟨B,fun s hs Φ hΦ => ?_⟩
    obtain ⟨_,hc,_,hy⟩ := hB s hs Φ hΦ
    exact ⟨_,hc,hy⟩

end OAI.NumberTheory.Langlands.MGL.TW
