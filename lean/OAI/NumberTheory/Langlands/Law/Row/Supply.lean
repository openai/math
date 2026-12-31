module

public import OAI.NumberTheory.Langlands.Law.Row.Window
import OAI.NumberTheory.Langlands.TransverseWeight
import OAI.NumberTheory.Langlands.ULPlan.TensorSub
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Getting row supply at a countably incomplete step
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Row

open CategoryTheory.Langlands

open Filter Transverse
open scoped Ac Topology

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
variable (X Y W a T : Step U A)

local notation "P" => U.ranked (fun _ => A)

theorem subr (d : ∀ i, Sb (X.rep i)) :
    (tRight Y).sub ((P).sub X d) =
      (P).sub (X ⊗ₒ Y) (fun i => (tRight (Y.rep i)).sub (d i)) := by
  rw [← Sb.tensor_top,← (P).sub_top Y,← (P).sub_tensor]
  exact (P).sub_congr _ (fun _ => Sb.tensor_top ..)

theorem subl (d : ∀ i, Sb (Y.rep i)) :
    (tLeft X).sub ((P).sub Y d) =
      (P).sub (X ⊗ₒ Y) (fun i => (tLeft (X.rep i)).sub (d i)) := by
  rw [← Sb.top_tensor,← (P).sub_top X,← (P).sub_tensor]
  exact (P).sub_congr _ (fun _ => Sb.top_tensor ..)

variable (d : ∀ i, Sb (X.rep i ⊗ₒ a.rep i))

theorem map_boost :
    boost ((P).sub (X ⊗ₒ a) d) W =
      (P).sub _ (fun i => boost (d i) (W.rep i)) := by
  change (tSwapRight _ _ _).hom.push ((tRight W).sub _) = _
  erw [subr,tSwapRight_hom,← (P).map_tAssoc_hom,← (P).map_tBraid_hom,
    ← (P).map_tBraid_hom,← (P).map_whiskerRight,
    ← (P).map_seq,← (P).map_seq,← (P).sub_push]
  rfl

theorem lim_ap (j : ∀ i, Sb (a.rep i ⊗ₒ T.rep i)) :
    Tendsto (fun i => ap (inflate (d i) (T.rep i)) (j i)) U.f
      (𝓝 (ap (inflate ((P).sub (X ⊗ₒ a) d) T) ((P).sub _ j))) := by
  rw [ap,seat,subl]
  have h : inflate ((P).sub (X ⊗ₒ a) d) T =
      (P).sub _ (fun i => inflate (d i) (T.rep i)) := by
    change (tAssoc _ _ _).hom.push ((tRight T).sub _) = _
    erw [subr,← (P).map_tAssoc_hom,← (P).sub_push]
    rfl
  erw [h,← (P).sub_inf]
  exact (U.ranked_transfers _).sb _ _

theorem lim_miss (f : ∀ i, Mor (X.rep i ⊗ₒ W.rep i) (Y.rep i)) :
    Tendsto (fun i => miss (f i) (boost (d i) (W.rep i))) U.f
      (𝓝 (miss ((P).map (X ⊗ₒ W) Y f) (boost ((P).sub (X ⊗ₒ a) d) W))) := by
  erw [miss,map_boost,← (P).map_whiskerRight,← (P).sub_ker,← (P).sub_inf]
  exact (U.ranked_transfers _).sb _ _

theorem limit_cert [AllLengths A] (f : ∀ i, Mor (X.rep i ⊗ₒ W.rep i) (Y.rep i))
    (w : ∀ i, len A (W.rep i) = 1) {e : I → ℝ} (pos : ∀ i, 0 < e i)
    (lim : Tendsto e U.f (𝓝 0))
    (h : ∀ i, Projects (len A) (f i) (len A (Y.rep i)) (e i)) :
    Certified ((P).map (X ⊗ₒ W) Y f) := by
  intro a D
  obtain ⟨d,rfl⟩ := (P).sub_surjective _ D
  choose t j k m using fun i => almost_certified (d i) (h i) (w i) (pos i)
  let T := (P).obj t ⟨1,Eventually.of_forall fun i => (k i).le⟩
  have r := U.ranked_transfers (fun _ => A)
  refine ⟨T,(P).sub _ j,tendsto_nhds_unique (r T)
    (tendsto_const_nhds.congr (fun i => (k i).symm)),?_⟩
  have n := lim_ap X a T d j
  have b := (n.sub ((r Y).mul (r.sb (a ⊗ₒ T) j))).add (((r a).mul lim).add lim)
  rw [mul_zero,add_zero,add_zero] at b
  exact le_of_tendsto_of_tendsto' (lim_miss X Y W a d f) b m

public theorem step_supply [ApproxAPI] [QLinear A] [AllLengths A]
    [U.CI] : Supply (Step U A) := by
  obtain ⟨e,pos,lim⟩ : ∃ e : I → ℝ, (∀ i, 0 < e i) ∧ Tendsto e U.f (𝓝 0) := by
    obtain ⟨g,h⟩ := UFrame.CI.exists_tendsto U
    exact ⟨fun i => 1 / (g i + 1 : ℝ),fun _ => by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat.comp h⟩
  intro X Y
  have h : Approx (len A) := ApproxAPI.approx (weighting_len A) AllLengths.exists_len
  choose w f k p using fun i => h (X.rep i) (Y.rep i) 1 (e i) zero_lt_one (pos i)
  let W := (P).obj w ⟨1,Eventually.of_forall fun i => (k i).le⟩
  refine ⟨W,(P).map _ _ f,tendsto_nhds_unique (U.ranked_transfers _ W)
    (tendsto_const_nhds.congr (fun i => (k i).symm)),
    limit_cert X (Y ⊗ₒ W) W f k pos lim (fun i => ?_)⟩
  change Projects (len A) (f i) (len A (Y.rep i ⊗ₒ w i)) (e i)
  rw [len_tObj,k,mul_one]
  exact p i

end OAI.NumberTheory.Langlands.Law.Row

