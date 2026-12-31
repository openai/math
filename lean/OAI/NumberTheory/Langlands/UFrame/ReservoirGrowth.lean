module

public import OAI.NumberTheory.Langlands.Reservoir
public import OAI.NumberTheory.Langlands.Length.Profile
import OAI.NumberTheory.Langlands.ULPlan.Transfers.ULPrefix
import OAI.NumberTheory.Langlands.UFrame.Saturation
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Growth characterizes pumped objects

Measure in the tank the prefix lengths by taking limits.
On an object in the image of the pump,
these are the brewed prefix lengths (bounded linear growth).
Conversely a growth bound suffices: shorten, removing components
with too high initial slope at infinitesimal cost.
-/

public section

namespace OAI.NumberTheory.Langlands.UFrame

open Filter Topology Depths

variable {I : Type*} (U : UFrame I)

/-- If the limit has bounded growth, the inputs can be shortened at negligible
expense for uniformly bounded growth. Simplification of the trimming argument
in P5 vertical descent. -/
theorem uniform_shorten [U.CI]
    (C : I → Ac) [∀ i, Abel (C i)] [∀ i, Measured (C i)] [∀ i, Depths (C i)]
    [∀ i, (len (C i)).DepthBounded] (X : ∀ i, C i) {r : ℝ}
    (h : ∀ d : ℝ, 0 < d → ∀ᶠ i in U.f, (len _).h (X i) d ≤ d * r) :
    ∃ δ : I → ℝ, Tendsto (fun i ↦ (len _).h (X i) (δ i)) U.f (𝓝 0) ∧
    ∀ᶠ i in U.f, (len _).profile (D (δ i) (X i)).obj 0 ≤ r := by
  obtain ⟨d, _, hd, hd0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨f, hf0, hf⟩ := U.diagonal (fun n ↦ h (d n) (hd n))
  refine ⟨fun i ↦ d (f i), ?_, ?_⟩
  · have hl : Tendsto (fun i ↦ d (f i) * r) U.f (𝓝 0) := by
      simpa only [zero_mul, Function.comp_apply] using (hd0.comp hf0).mul_const r
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (.of_forall fun i ↦ (len _).h_nonneg ..)
      (hf.mono fun i hi ↦ hi (f i) le_rfl)
  · filter_upwards [hf] with i hi
    rw [(len _).profile_D _ (hd _).le le_rfl, add_zero]
    apply le_of_mul_le_mul_left _ (hd (f i))
    rw [mul_comm]
    exact ((len _).profile_mul_le_h _ (hd (f i)).le).trans (hi _ le_rfl)

end OAI.NumberTheory.Langlands.UFrame

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open scoped Ac
open Filter Topology Depths Win

variable [Serre.Available.{0}] {I : Type} (U : UFrame I) (P : I → Cloud)

variable [Brew] {w : ℝ}

/-- Prefix length of a tank object. -/
def gauge (M : (U.tank P w).cat) (d : ℝ) : ℝ :=
  limUnder U.f (fun i ↦ (len _).h (incl (M.rep i)) d)

private theorem gauges :
    (∀ (M : (U.tank P w).cat) d,
      Tendsto (fun i ↦ (len _).h (incl (M.rep i)) d) U.f (𝓝 (U.gauge P M d))) ∧
    (∀ {M N : (U.tank P w).cat}, IsoA M N → ∀ d, U.gauge P M d = U.gauge P N d) ∧
    (∀ X d, U.gauge P (U.pump P w X) d = (len _).h (incl X) d) := by
  have HT : (U.cistern P).Transfers _ _ := U.ranked_transfers _
  obtain ⟨D', hD, _⟩ := DepthStepping.exists_depths (U.cistern P)
    _ (fun i ↦ (P i).W.balanced) HT
  have eq (M : (U.tank P w).cat) (d) :
      U.gauge P M d = (len _).h (U.tankIncl P w M) d :=
    (HT.h hD (U.tankIncl P w M) d).limUnder_eq
  refine ⟨fun M d ↦ ?_, fun {M N} e d ↦ ?_, fun X d ↦ ?_⟩
  · rw [eq]
    exact HT.h hD _ d
  · rw [eq, eq]
    exact (len _).h_iso ((U.tankIncl P w).iso e) _
  · rw [eq]
    refine ((len _).h_iso ((U.pumpChart P w).app X) d).trans ?_
    exact tendsto_nhds_unique (HT.h hD (U.jarIncl P (incl X)) d)
      ((U.jar_transfers P).h (U.jar_preservesDepth P) (incl X) d)

theorem tendsto_gauge (M : (U.tank P w).cat) (d : ℝ) :
    Tendsto (fun i ↦ (len _).h (incl (M.rep i)) d) U.f (𝓝 (U.gauge P M d)) :=
  (gauges U P).1 M d

theorem gauge_iso {M N : (U.tank P w).cat} (e : IsoA M N) (d : ℝ) :
    U.gauge P M d = U.gauge P N d :=
  (gauges U P).2.1 e d

theorem gauge_pump (X : Win (U.brew P).C w) (d : ℝ) :
    U.gauge P (U.pump P w X) d = (len _).h (incl X) d :=
  (gauges U P).2.2 X d

theorem pumped_iff [U.CI] (M : (U.tank P w).cat) :
    (∃ X, Nonempty (IsoA (U.pump P w X) M)) ↔
      ∃ r, ∀ d, 0 < d → U.gauge P M d ≤ d * r := by
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    have := (U.brew P).W.depthBounded
    refine ⟨(len _).profile (incl X) 0, fun d hd ↦ ?_⟩
    rw [← U.gauge_iso P e, U.gauge_pump]
    simpa only [max_eq_left hd.le] using
      ((len _).profile_zero_le_iff (incl X) _).mp le_rfl d
  rintro ⟨r, hr⟩
  have inst : ∀ i, (len (P i).C).DepthBounded := fun i ↦ (P i).W.depthBounded
  let Z := U.tankIncl P w M
  have hb (d : ℝ) (hd : 0 < d) :
      ∀ᶠ i in U.f, (len _).h (Z.rep i) d ≤ d * (r + 1) :=
    (U.tendsto_gauge P M d).eventually
      (ge_mem_nhds ((hr d hd).trans_lt (mul_lt_mul_of_pos_left (lt_add_one r) hd)))
  obtain ⟨δ, hl, hs⟩ := U.uniform_shorten _ Z.rep hb
  let S i := D (δ i) (Z.rep i)
  have hk (i) : Killed w (S i).obj :=
    (killed (M.rep i)).sub _
  let Y := (U.jar P).obj (fun i ↦ (S i).obj) ((U.jar_ok P _).mpr
    ⟨w, r+1, hs.mono fun i hi ↦ ⟨hk i, ((len _).profile_zero_le_iff ..).mp hi⟩⟩)

  have hy : Killed w Y := by
    change D w Y = ⊥
    rw [← (U.jar_preservesDepth P).sub_D, ← (U.jar P).sub_bot Y]
    exact (U.jar P).sub_congr Y hk
  let Y' := U.jarIncl P Y
  have HT : (U.cistern P).Transfers _ _ := U.ranked_transfers _
  have eq : len _ Y' = len _ Z := by
    rw [← add_zero (len _ Y')]
    exact tendsto_nhds_unique ((HT Y').add hl)
      ((HT Z).congr (fun i ↦ ((len _).sb_D_add_h (Z.rep i) (δ i)).symm))
  let f := (U.cistern P).map Y' Z (fun i ↦ (S i).incl)
  have hf : f.Monic :=
    (U.cistern P).map_monic _ _ (.of_forall fun i ↦ (S i).incl_monic)
  have hi : f.IsIso :=
    hf.isIso ((len_faithful _).epic_of_rk (((len _).rk_monic hf).trans eq))
  let X : Win (U.brew P).C w := ⟨Y, hy⟩
  exact ⟨X, ⟨(U.tankIncl_sat P w).full.preimageIso (U.tankIncl_sat P w).faithful
    (((U.pumpChart P w).app X).trans hi.iso)⟩⟩

end OAI.NumberTheory.Langlands.UFrame
