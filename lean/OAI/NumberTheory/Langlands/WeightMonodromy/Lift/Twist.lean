module

public import OAI.NumberTheory.Langlands.Tilt.GaloisTilt
public import OAI.NumberTheory.Langlands.TiltOfCp
import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Core

/-!
# Twists

The monoid of isometric endomorphisms of the tilt with pointwise topology.
The Galois group embeds. We will show that small `width` forces proximity to
the Galois group.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open Filter Topology

variable {p : ℕ} [Fact p.Prime]

local notation "K" => Tilt p (Cp p)

/-- An isometric endomorphism of the tilt. -/
structure Twist (p : ℕ) [Fact p.Prime] where
  hom : Tilt p (Cp p) →+* Tilt p (Cp p)
  norm_hom (x) : ‖hom x‖ = ‖x‖

namespace Twist

@[ext]
lemma ext {g h : Twist p} (he : ∀ x, g.hom x = h.hom x) : g = h := by
  have e : g.hom = h.hom := RingHom.ext he
  cases g; cases h; cases e; rfl

lemma isometry (g : Twist p) : Isometry g.hom :=
  Isometry.of_dist_eq (fun x y => by rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_hom])

attribute [simp] norm_hom

instance : Monoid (Twist p) where
  one := ⟨RingHom.id _, fun _ => rfl⟩
  mul g h := ⟨g.hom.comp h.hom, by simp⟩
  one_mul _ := ext fun _ => rfl
  mul_one _ := ext fun _ => rfl
  mul_assoc _ _ _ := ext fun _ => rfl

instance : IsLeftCancelMul (Twist p) where
  mul_left_cancel g _ _ eq := ext fun x => g.isometry.injective (congrArg (fun f => f.hom x) eq)

@[simp] lemma one_hom (x : K) : (1 : Twist p).hom x = x := rfl

lemma mul_hom (g h : Twist p) (x : K) : (g*h).hom x = g.hom (h.hom x) := rfl

instance : TopologicalSpace (Twist p) :=
  .induced (fun g => (g.hom : K → K)) inferInstance

lemma embedding : IsEmbedding (fun g : Twist p => (g.hom : K → K)) :=
  ⟨⟨rfl⟩, fun _ _ e => ext (congrFun e)⟩

instance : T2Space (Twist p) := embedding.t2Space

variable {ι : Type*} {l : Filter ι} {f : ι → Twist p} {g : Twist p}

lemma tendsto_iff : Tendsto f l (𝓝 g) ↔ ∀ x, Tendsto (fun i => (f i).hom x) l (𝓝 (g.hom x)) :=
  embedding.isInducing.tendsto_nhds_iff.trans tendsto_pi_nhds

@[fun_prop] lemma continuous_hom (x : K) : Continuous (fun g : Twist p => g.hom x) :=
  (continuous_apply x).comp embedding.continuous

lemma tendsto_of_sharp
    (h : ∀ x, Tendsto (fun i => ((f i).hom x).sharp) l (𝓝 (g.hom x).sharp)) :
    Tendsto f l (𝓝 g) := by
  refine tendsto_iff.mpr fun x => Tilt.isEmbedding_val.isInducing.tendsto_nhds_iff.mpr
    (tendsto_pi_nhds.mpr fun n => ?_)
  induction n generalizing x with
  | zero => exact h x
  | succ n ih =>
    obtain ⟨y, hy⟩ := (frobeniusEquiv _ p).surjective x
    rw [← show y ^ p = x from hy]
    simp only [Function.comp_def, map_pow, Tilt.val_pow, Tilt.val_pow_p]
    exact ih y

lemma tendsto_hom (hf : Tendsto f l (𝓝 g)) {u : ι → K} {x : K}
    (hu : Tendsto u l (𝓝 x)) : Tendsto (fun i => (f i).hom (u i)) l (𝓝 (g.hom x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Metric.tendsto_nhds.mp hu ε he, Metric.tendsto_nhds.mp
    (tendsto_iff.mp hf x) ε he] with i hx hg
  exact (dist_triangle_max _ ((f i).hom x) _).trans_lt
    (max_lt (((f i).isometry.dist_eq ..).trans_lt hx) hg)

instance : ContinuousMul (Twist p) where
  continuous_mul := continuous_iff_continuousAt.mpr fun _ =>
    tendsto_iff.mpr fun x => tendsto_hom continuous_fst.continuousAt
      (tendsto_iff.mp continuous_snd.continuousAt x)

/-- Width, measuring the deviation on cyclotomic coordinates. -/
def width (h : Twist p) : ℝ :=
  ‖(h.hom (Tilt.eps p)).sharp - 1‖

@[fun_prop] lemma continuous_width : Continuous (width (p := p)) := by
  unfold width
  fun_prop

lemma width_nonneg (h : Twist p) : 0 ≤ h.width := norm_nonneg _

/-- The Galois twists. -/
def gal : Gp p →* Twist p where
  toFun g := ⟨Tilt.galois g, Tilt.norm_smul_galois g⟩
  map_one' := ext fun x => one_smul (Gp p) x
  map_mul' g h := ext fun x => mul_smul g h x

lemma gal_hom (g : Gp p) (x : K) : (gal g).hom x = g • x := rfl

@[simp] lemma width_gal (g : Gp p) : (gal g).width = 0 := by simp [width, gal_hom]

@[fun_prop] lemma continuous_gal : Continuous (gal (p := p)) :=
  embedding.isInducing.continuous_iff.mpr (continuous_pi fun _ =>
    continuous_id.smul continuous_const)

lemma injective_gal : Function.Injective (gal (p := p)) := by
  intro g h e
  ext x
  change g • x = h • x
  apply (algebraMap _ (Cp p)).injective
  obtain ⟨y, hy⟩ := exists_tilt_val (algebraMap _ (Cp p) x)
  rw [← Cp.smul_algebraMap, ← Cp.smul_algebraMap, ← hy, ← Tilt.sharp_smul,
    ← Tilt.sharp_smul, ← gal_hom, ← gal_hom, e]

lemma isEmbedding_gal : IsEmbedding (gal (p := p)) :=
  (continuous_gal.isClosedEmbedding injective_gal).isEmbedding

end Twist
end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
