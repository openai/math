module

public import OAI.NumberTheory.RankCircuits.Assembly.Lift
public import OAI.NumberTheory.RankCircuits.Assembly.MeshResidue

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology


open Window MeasureTheory

structure Rib (P : Mesh) (θ : ℝ) where
  wind : P.I → Vane θ
  sin_ne : sin θ ≠ 0

namespace Rib

variable {P : Mesh} {θ : ℝ} (R : Rib P θ)

def dust : Dust P.I P.d θ where
  pos := P.place
  range := P.site
  wind := R.wind
  avg := P.span
  position f hf := by rw [← intervalIntegral.integral_of_le P.hd.le]; exact P.position f hf

def shell := (R.dust.exists_blended R.sin_ne).choose

def rail := R.shell.rail P.hd

def site (n : ℤ) (i : P.I) : ℝ := P.place i + n * P.d

def sample (f : RailPoint → ℝ) (n : ℤ) (i : P.I) : ℝ :=
  ∫ v, f (site n i, rot (n * θ) v) ∂(R.wind i).μ


variable {G : Scale}

lemma pin
    (a b : ℝ) (hlen : b ≤ a + P.d)
    (f : RailPoint → ℝ) (hf : Continuous f)
    {C : ℝ} (hc : ∀ z, z.1 ∈ Set.Ioc a b → |f z| ≤ C)
    (A : P.I → G.R) (hA : Legal A) (hn : ∀ i, 0 ≤ₐ[2] A i)
    (h : ∀ n i, site n i ∈ Set.Ioo a b → G.ofReal (R.sample f n i) ≤ₐ[2] A i) :
    G.ofReal (∫ z, f z ∂R.rail.strip (Set.Ioc a b)) ≤ₐ[2] reval P.measure A := by
  classical
  let F n i := if site n i ∈ Set.Ioo a b then max (R.sample f n i) 0 else 0
  have k n i : 0 ≤ F n i ∧ F n i ≤ max C 0 := by
    unfold F
    split_ifs with hi
    · refine ⟨le_max_right .., max_le_max (le_of_abs_le ?_) le_rfl⟩
      exact abs_int_le (fun _ => hc _ (Set.Ioo_subset_Ioc_self hi))
    · exact ⟨le_rfl,le_max_right ..⟩
  have u n x y (hx : a ≤ x) (hy : y ≤ b) (hs : Set.Ioc x y ⊆ stretch P.d n) :
      ∫ z, f z ∂R.rail.strip (Set.Ioc x y) ≤ P.span.eval (F n) := by
    refine R.dust.rail_dominates P.hd (R.dust.exists_blended R.sin_ne).choose_spec
      n x y hs _ hf (fun z hz => hc _ (Set.Ioo_subset_Ioc_self (Set.Ioo_subset_Ioo hx hy hz)))
      _ (k n) ?_
    intro i hi
    have hh : site n i ∈ Set.Ioo a b := Set.Ioo_subset_Ioo hx hy hi
    rw [show F n i = _ from ite_eq_left hh]
    exact le_max_left ..
  obtain ⟨n,ha,hb⟩ := (stretch_unique P.hd a).exists
  let t := n*P.d + P.d
  change a ≤ t at hb
  have q : ∫ z, f z ∂R.rail.strip (Set.Ioc a b) ≤ P.span.eval (F n + F (n+1)) := by
    rw [map_add]
    rcases le_total b t with ht|ht
    · exact (u _ _ _ le_rfl le_rfl (Set.Ioc_subset_Ioc ha.le ht)).trans
        (le_add_of_nonneg_right (P.span.pos _ _ (k _)))
    have i x y (hx : a ≤ x) (hy : y ≤ b) :
        Integrable f (R.rail.strip (Set.Ioc x y)) :=
      Integrable.of_bound hf.aestronglyMeasurable C
        (by
          unfold Rail.strip
          filter_upwards [ae_restrict_mem (measurable_fst measurableSet_Ioc)] with z hz
          exact hc _ (Set.Ioc_subset_Ioc hx hy hz))
    rw [Rail.strip, ← Set.Ioc_union_Ioc_eq_Ioc hb ht, Set.preimage_union,
      Measure.restrict_union ((Set.Ioc_disjoint_Ioc_of_le le_rfl).preimage _)
        (measurable_fst measurableSet_Ioc),
      ← Rail.strip, ← Rail.strip, integral_add_measure (i _ _ le_rfl ht) (i _ _ hb le_rfl)]
    refine add_le_add (u _ _ _ le_rfl ht (Set.Ioc_subset_Ioc ha.le le_rfl))
      (u _ _ _ hb le_rfl ?_)
    simp only [stretch,Int.cast_add,Int.cast_one, add_mul, one_mul]
    exact Set.Ioc_subset_Ioc le_rfl (hlen.trans (by gcongr))

  refine (AlmostLE.of_le ((St.cast_le _ ..).mpr q)).trans
    (P.span_le_r _ ⟨2*max C 0, fun i => ?_⟩ _ hA ?_)
  · rw [Pi.add_apply]
    cash only [k n i,k (n+1) i]
  intro i
  rw [Pi.add_apply]
  unfold F
  split_ifs with h₁ h₂ h₂
  · simp only [Set.mem_Ioo,site,Int.cast_add,Int.cast_one] at h₁ h₂
    exfalso
    linarith [h₁.1,h₂.2]
  · rw [add_zero,St.cast_max,St.cast_zero]
    trop only [h _ i h₁,hn i]
  · rw [zero_add,St.cast_max,St.cast_zero]
    trop only [h _ i h₂,hn i]
  · rw [zero_add,St.cast_zero]
    exact hn i
