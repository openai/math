module

public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial.Film

/-!
# Refrain: Costing a microscopic array
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Aerial


open Filter Depths
open scoped Ac Topology

set_option autoImplicit false

universe u

variable {I : Type u} {U : UFrame I} [Serre.Available.{u}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  {X : Aerial C} {v : Viewport U}

structure Charged (v : Viewport U) (h r : ℝ) (x : X.Frames v) : Prop where
  bound : ∀ c : ℝ, r < c → X.Rated v h c x

variable {h r : ℝ} {x : X.Frames v}

omit [Serre.Available] [∀ i, LocalCore (C i)] in
lemma Charged.of_rate {u : I → ℝ}
    (l : Tendsto (fun i => u i / X.unit i) U.f (𝓝 r))
    (bound : ∀ᶠ i in U.f, AtRate (v.width i * h) (u i) (x i)) :
    Charged v h r x := by
  refine ⟨fun c hc => ?_⟩
  filter_upwards [bound, l.eventually (ge_mem_nhds hc)] with i hi le
  rw [mul_comm _ c]
  exact hi.mono le_rfl ((div_le_iff₀ (X.unit_pos i)).mp le)

lemma Charged.shows (a : Charged v h r x) :
    (X.sound v).Shows x ((X.sound v).capture x) :=
  (a.bound _ (lt_add_one _)).shows_capture

lemma Gloss.tail {y : X.Pic v} (b : X.Gloss v h r y) : TailLE y ⊥ r := by
  intro t tp
  obtain ⟨x, e, hx⟩ := b
  rw [← Snapshot.rk_film]
  refine le_of_tendsto (e.film t).tendsto ?_
  filter_upwards [hx] with i hi
  have k : AtRate (v.width i * t) (X.unit i * r)
      (x i ⊓ (tau (v.width i * t) _).ker) :=
    ⟨killed_cut_iff.mpr (inf_le_right.trans (tau_ker ..).le),
      (rate_le inf_le_left).trans hi.le⟩
  refine (div_le_iff₀ ((X.sound v).scale_pos i)).mpr (k.bound.trans_eq ?_)
  rw [max_eq_left (mul_pos (v.width_pos i) tp).le]
  change _ = _ * (v.width i * X.unit i)
  ring

lemma Charged.tail (a : Charged v h r x) : TailLE ((X.sound v).capture x) ⊥ r := by
  intro t tp
  exact ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi r)
    (tendsto_const_nhds.mul tendsto_id)) (Eventually.mono self_mem_nhdsWithin fun c hc =>
      Gloss.tail ⟨_, a.shows, a.bound _ hc⟩ _ tp)

end OAI.NumberTheory.Langlands.LatticeModifications.Aerial
