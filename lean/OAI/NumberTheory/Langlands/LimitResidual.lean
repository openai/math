module

public import OAI.NumberTheory.Langlands.BT.Limit
public import OAI.NumberTheory.Langlands.ResidualBasic
public import OAI.NumberTheory.Langlands.XUL

/-!
# Maps to BT ultralimits with a residual

A metric residual passes from the source spaces to the limit.
Indeed take the full metric ultralimit first; passing from that to
the BT limit also gives a map with metric residual (tail loss).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open Filter Topology

section
variable {X Y Z : Type*} [Dist X] [Dist Y]

def scaledResidual (s : ℝ) (f : X → Y) (x y : X) :=
  √((s * dist x y)^2 - dist (f x) (f y)^2)

structure HasScaledResidual (s : ℝ) (f : X → Y) : Prop where
  dist_le (x y : X) : dist (f x) (f y) ≤ s * dist x y
  triangle (x y z : X) :
    scaledResidual s f x z ≤ scaledResidual s f x y + scaledResidual s f y z

lemma HasScaledResidual.of_scale [Dist Z] {f : X → Y} (hf : HasResidual f)
    (g : Y → Z) {s : ℝ} (hs : 0 ≤ s) (hg : ∀ x y, dist (g x) (g y) = s * dist x y) :
    HasScaledResidual s (fun x => g (f x)) where
  dist_le x y := by rw [hg]; exact mul_le_mul_of_nonneg_left (hf.dist_le x y) hs
  triangle x y z := by
    have h (a b) : scaledResidual s (fun t => g (f t)) a b = s * residual f a b := by
      rw [scaledResidual, residual, hg, mul_pow, mul_pow, ← mul_sub,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs]
    rw [h, h, h, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hf.triangle ..) hs


end

open scoped NNReal
variable {I : Type*} {u : Ultrafilter I} {s : I → ℝ≥0}
    {Xi Yi : I → Type*} [∀ i, MetricSpace (Xi i)] [∀ i, Zero (Xi i)]
    [∀ i, MetricSpace (Yi i)] [∀ i, Zero (Yi i)]
    {X Y : Type*} [MetricSpace X] [Zero X] [MetricSpace Y] [Zero Y]

lemma XUL.Rep.unit_dist {U : XUL u 1 Yi Y} {a b x y}
    (ha : U.Rep a x) (hb : U.Rep b y) :
    Tendsto (fun i => Dist.dist (a i) (b i)) u (𝓝 (Dist.dist x y)) := by simpa using ha.dist hb

lemma XUL.residual (U : XUL u s Xi X) (V : XUL u 1 Yi Y) (f : ∀ i, Xi i → Yi i)
    (hz : ∀ i, f i 0 = 0) (hf : ∀ i, HasScaledResidual (s i) (f i)) :
    ∃ g : X → Y, HasResidual g ∧
      ∀ ⦃x xs⦄, U.Rep xs x → V.Rep (fun i => f i (xs i)) (g x) := by
  let seqF x i := f i (U.seq x i)
  have bd x : UltraBound u 1 0 (seqF x) := by
    obtain ⟨c, hc⟩ := (U.rep_seq x).bound
    refine ⟨c, ?_⟩
    filter_upwards [hc] with i hi
    simp only [Pi.one_apply, NNReal.coe_one, one_mul, Pi.zero_apply]
    rw [← hz i]
    exact ((hf i).dist_le _ _).trans hi
  choose g hg using fun x => V.exists_lim (bd x)
  have h (x y) : Tendsto
      (fun i => scaledResidual (s i) (f i) (U.seq x i) (U.seq y i)) u (𝓝 (Langlands.residual g x y)) :=
    ((((U.rep_seq x).dist (U.rep_seq y)).pow 2).sub (((hg x).unit_dist (hg y)).pow 2)).sqrt
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro x y
    exact le_of_tendsto_of_tendsto' ((hg x).unit_dist (hg y))
      ((U.rep_seq x).dist (U.rep_seq y)) (fun i => (hf i).dist_le ..)
  · intro x y z
    exact le_of_tendsto_of_tendsto' (h x z) ((h x y).add (h y z)) (fun i => (hf i).triangle ..)
  · intro x xs hx
    apply (hg x).rep_iff.mpr
    simp only [Pi.one_apply, NNReal.coe_one, one_mul]
    exact squeeze_zero (fun _ => dist_nonneg) (fun i => (hf i).dist_le ..)
      ((U.rep_seq x).rep_iff.mp hx)

variable [∀ i, Lattice (Yi i)] [∀ i, Ranked (Yi i)] [∀ i, BT (Yi i)] [∀ i, BTMetric (Yi i)]
    [Lattice Y] [Ranked Y] [BT Y] [BTMetric Y]

namespace BT.Limit

lemma residual_projection (U : XUL u 1 Yi X) (L : Limit u Yi Y) :
    ∃ g : X → Y, HasResidual g ∧ ∀ ⦃x xs⦄, U.Rep xs x → L.Rep xs (g x) := by
  choose g hg using fun x => (L.rep_iff (U.seq x)).mpr (by
    simpa only [Bounded, UltraBound, Pi.zero_apply, Pi.one_apply, NNReal.coe_one, one_mul]
      using (U.rep_seq x).bound)
  have h (x y) := (U.rep_seq x).unit_dist (U.rep_seq y)
  refine ⟨g, ⟨fun x y => (hg x).dist_le (hg y) (h x y),
    fun x y z => (hg x).residual_triangle (hg y) (hg z) (h x z) (h x y) (h y z)⟩, ?_⟩
  intro x xs hx
  exact (hg x).of_dist (by simpa using (U.rep_seq x).unit_dist hx)

lemma residual_limit (U : XUL u s Xi X) (L : Limit u Yi Y) (f : ∀ i, Xi i → Yi i)
    (hz : ∀ i, f i 0 = 0) (hf : ∀ i, HasScaledResidual (s i) (f i)) :
    ∃ g : X → Y, HasResidual g ∧
      ∀ ⦃x xs⦄, U.Rep xs x → L.Rep (fun i => f i (xs i)) (g x) := by
  let V := XUL.ultraLimit u 1 Yi
  obtain ⟨g, hg, hg'⟩ := U.residual V f hz hf
  obtain ⟨q, hq, hq'⟩ := L.residual_projection V
  exact ⟨q ∘ g, hq.comp hg, fun _ _ hx => hq' (hg' hx)⟩

end BT.Limit
end OAI.NumberTheory.Langlands
