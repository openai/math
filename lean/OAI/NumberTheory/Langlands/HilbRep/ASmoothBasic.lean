module

public import OAI.NumberTheory.Langlands.AutRealization
public import OAI.NumberTheory.Langlands.HilbRep.SemiTopology
import OAI.NumberTheory.Langlands.Continuity
import OAI.NumberTheory.Langlands.HilbRep.MapSemi

/-!
# Basic adelic smooth calculus and seminorms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open _root_.MeasureTheory Filter Topology
open MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

local notation "A" => ArchGL n F

variable (π : HilbRep (MGL n (Adele F)))

lemma aρ_one (v : π.ASmooth) :
    π.aρ 1 v = v := by rw [map_one]; rfl

lemma aρ_mul (g h : G) (v : π.ASmooth) :
    π.aρ (g * h) v = π.aρ g (π.aρ h v) := by rw [map_mul]; rfl

lemma aρ_mem {g : G} {m m' : ℕ}
    (h : ∀ k ∈ levelK n F m', g⁻¹ * k * g ∈ levelK n F m)
    {v : π.ASmooth} (hv : v ∈ π.aLevel m) :
    π.aρ g v ∈ π.aLevel m' := by
  rw [mem_aLevel_iff] at *
  intro k hk
  rw [← aρ_mul, show k * g = g * (g⁻¹ * k * g) by group, aρ_mul, hv _ (h k hk)]

lemma adρ_mem (X : LieAlg A) {m : ℕ} {v : π.ASmooth} (hv : v ∈ π.aLevel m) :
    π.adρ X v ∈ π.aLevel m := π.adρs_mem _ hv

lemma val_adρ (X : LieAlg A) (v : π.ASmooth) :
    (π.adρ X v).val = π.arch.dρ X v.val := rfl

@[simp]
lemma adρs_nil (v : π.ASmooth) : π.adρs [] v = v := rfl

lemma adρs_cons (X : LieAlg A) (xs) (v : π.ASmooth) :
    π.adρs (X :: xs) v = π.adρ X (π.adρs xs v) := rfl

lemma val_aρ (g : G) (v : π.ASmooth) :
    (π.aρ g v).val = π.arch.sρ (MGL.arch g)
      (smoothMap _ (π.finite_intertwines (MGL.finite g)) v.val) := rfl

lemma adρs_aρ (xs) (g : G) (v : π.ASmooth) :
    π.adρs xs (π.aρ g v) =
      π.aρ g (π.adρs (xs.map (LieAlg.Ad (MGL.arch g)⁻¹)) v) := by
  apply Subtype.ext
  rw [val_adρs, val_aρ, dρs_sρ, ← smoothMap_dρs, val_aρ, val_adρs]

section

variable {α : Type*} [TopologicalSpace α]

lemma continuous_adρ_apply {X : α → LieAlg A} {v : α → π.ASmooth}
    (hX : Continuous X) (hv : Continuous v) :
    Continuous (fun a => π.adρ (X a) (v a)) :=
  continuous_induced_rng.mpr (π.arch.continuous_dρ_apply hX hv.subtype_val)

lemma continuous_aρ_apply {g : α → G} {v : α → π.ASmooth}
    (hg : Continuous g) (hv : Continuous v) :
    Continuous (fun a => π.aρ (g a) (v a)) := by
  refine continuous_induced_rng.mpr
    (π.arch.continuous_sρ_apply (continuous_arch.comp hg)
      (v := fun a => smoothMap _ (π.finite_intertwines (MGL.finite (g a))) (v a).val) ?_)
  refine π.arch.smooth_continuous_iff.mpr fun xs => ?_
  simp_rw [← smoothMap_dρs, val_smoothMap]
  exact π.continuous_ρ_apply (continuous_finite.comp hg).subtype_val
    (π.arch.smooth_continuous_iff.mp hv.subtype_val xs)

lemma continuous_aρ (v : π.ASmooth) :
    Continuous (fun g => π.aρ g v) :=
  π.continuous_aρ_apply continuous_id continuous_const

end

lemma aSemi_zero (v : π.ASmooth) : π.aSemi 0 v = ‖π.aVal v‖ := rfl

lemma aSemi_mono : Monotone π.aSemi :=
  fun _ _ h v => π.arch.semi_mono h v.val

lemma continuous_aSemi (d : ℕ) : Continuous (π.aSemi d) :=
  (π.arch.continuous_semi d).comp continuous_subtype_val

lemma aSemi_le_iff (d : ℕ) (v : π.ASmooth) (b : ℝ) :
    π.aSemi d v ≤ b ↔
    ∀ xs : List (LieAlg A), xs.length ≤ d → (∀ X ∈ xs, ‖X‖ ≤ 1) → ‖π.aVal (π.adρs xs v)‖ ≤ b :=
  π.arch.semi_le_iff d v.val b

lemma aSemi_adρ_le (d : ℕ) (X) (v : π.ASmooth) :
    π.aSemi d (π.adρ X v) ≤ ‖X‖ * π.aSemi (d+1) v :=
  π.arch.semi_dρ_le ..

lemma aSemi_aρ_le (d : ℕ) (g : G) (v : π.ASmooth) {c : ℝ} (hc : 1 ≤ c)
    (had : ∀ X, ‖LieAlg.Ad (MGL.arch g)⁻¹ X‖ ≤ c * ‖X‖) :
    π.aSemi d (π.aρ g v) ≤ ‖π.ρ g‖ * c ^ d * π.aSemi d v := by
  rw [aSemi_le_iff, mul_assoc]
  intro xs hd hx
  rw [adρs_aρ, aVal_aρ]
  refine ((π.ρ g).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine π.arch.norm_dρs_le_of_forall_le hc (by rwa [List.length_map]) ?_ v.val
  intro Y hY
  obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hY
  exact (had X).trans (mul_le_of_le_one_right (zero_le_one.trans hc) (hx X hX))

lemma withSeminorms_aSemi : WithSeminorms π.aSemi :=
  π.aSub.subtype.withSeminorms_induced π.arch.withSeminorms_semi

lemma aLevel_exists_le_aSemi {m : ℕ} (p : Seminorm ℂ (π.aLevel m)) (hp : Continuous p) :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ v : π.aLevel m, p v ≤ C * π.aSemi d v := by
  obtain ⟨s, C, hC, h⟩ := Seminorm.bound_comp_of_isInducing hp π.withSeminorms_aSemi
    (f := (π.aLevel m).subtype) .subtypeVal
  have hh : s.sup π.aSemi ≤ π.aSemi (s.sup id) :=
    Finset.sup_le fun _ hd => π.aSemi_mono (Finset.le_sup (f := id) hd)
  refine ⟨s.sup id, C, NNReal.coe_pos.mpr (pos_of_ne_zero hC), fun v => (h v).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (hh v) C.coe_nonneg

section

variable {π} {σ : HilbRep (MGL n (Adele F))} (T : π →L[ℂ] σ) (h : π.Intertwines σ T)
include h

lemma arch_intertwines : π.arch.Intertwines σ.arch T := fun _ _ => h _ _

def aMap : π.ASmooth →L[ℂ] σ.ASmooth :=
  (smoothMap _ (arch_intertwines T h)).restrict fun _ hx =>
    ((π.mem_aSub).mp hx).mono fun k hk => by rw [val_smoothMap, ← h, hk]

@[simp]
lemma aVal_aMap (v) : σ.aVal (aMap T h v) = T (π.aVal v) := rfl

lemma aMap_adρs (xs) (v) :
    aMap T h (π.adρs xs v) = σ.adρs xs (aMap T h v) :=
  Subtype.ext (smoothMap_dρs _ (arch_intertwines T h) xs v.val)

lemma aMap_aρ (g) (v) :
    aMap T h (π.aρ g v) = σ.aρ g (aMap T h v) := by
  apply σ.aVal_injective
  rw [aVal_aMap, aVal_aρ, aVal_aρ, aVal_aMap]
  exact h _ _

lemma aMap_mem {m} {v} (hv : v ∈ π.aLevel m) :
    aMap T h v ∈ σ.aLevel m := by
  rw [mem_aLevel_iff] at *
  intro k hk
  rw [← aMap_aρ, hv k hk]

lemma aSemi_aMap_le (d) (v) :
    σ.aSemi d (aMap T h v) ≤ ‖T‖ * π.aSemi d v :=
  semi_smoothMap_le _ (arch_intertwines T h) d v.val

end

lemma aρ_center_mem {g : G} (hg : ∀ k, Commute g k)
    {m} {v} (hv : v ∈ π.aLevel m) :
    π.aρ g v ∈ π.aLevel m := π.aρ_mem (fun k hk => by rwa [mul_assoc, ← (hg k).eq,
      inv_mul_cancel_left]) hv

lemma aSemi_aρ_center_le (hu : π.Unitary) {g : G} (hg : ∀ k, Commute g k) (d) (v) :
    π.aSemi d (π.aρ g v) ≤ π.aSemi d v := by
  have h : π.Intertwines π (π.ρ g) :=
    fun k x => DFunLike.congr_fun ((hg k).map π.ρ).eq x
  rw [show π.aρ g v = aMap (π.ρ g) h v by
    exact π.aVal_injective (π.aVal_aρ ..)]
  exact (aSemi_aMap_le _ _ _ _).trans
    (mul_le_of_le_one_left (apply_nonneg _ _) (hu.opNorm_le g))

end OAI.NumberTheory.Langlands.HilbRep
