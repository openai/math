module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Haar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open Filter Topology

namespace Pad
open Amp

@[no_expose] def flat (X : Type*) [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [CompactSpace X] : Amp X :=
  haar (Multiplicative X)

variable {X Y : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [CompactSpace X]
    [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [CompactSpace Y]

lemma flat_prod : flat (X × Y) = (flat X).prod (flat Y) := by
  have h := (avg_haar (G := Multiplicative X)).prod (avg_haar (G := Multiplicative Y))
  rw [Subgroup.top_prod_top] at h
  exact (avg_haar (G := Multiplicative (X × Y))).unique h

lemma flat_pair {f : X × Y → ℂ} (hf : Continuous f) :
    flat (X × Y) f = flat X (fun x => flat Y (fun y => f (x,y))) := by
  rw [flat_prod, prod_apply _ _ hf]

lemma flat_add (x : X) {f : X → ℂ} (hf : Continuous f) :
    flat X (fun y => f (x+y)) = flat X f := by
  have h := point_mul_apply (Multiplicative.ofAdd x)
    (haar (Multiplicative X)) (G := Multiplicative X) (f := f) hf
  rw [avg_haar.left _ (Subgroup.mem_top _)] at h
  exact h.symm

lemma flat_add' (x : X) {f : X → ℂ} (hf : Continuous f) :
    flat X (fun y => f (y+x)) = flat X f := by
  simpa only [add_comm x] using flat_add x hf

lemma flat_mass : (flat X).mass = 1 := (avg_haar (G := Multiplicative X)).mass

lemma flat_const (z : ℂ) : flat X (fun _ => z) = z := by
  rw [eval_const, flat_mass, one_mul]

lemma flat_mirror : (flat X).mirror = flat X :=
  (avg_haar (G := Multiplicative X)).mirror_eq

lemma flat_bound : (flat X).Bound 1 Set.univ :=
  bound_haar (G := Multiplicative X)

lemma flat_congr {f g : X → ℂ} (h : ∀ x, f x = g x) : flat X f = flat X g :=
  congrArg _ (funext h)

lemma flat_value {f : X → ℂ} {z : ℂ} (h : ∀ x, f x = z) : flat X f = z :=
  (flat_congr h).trans (flat_const z)

lemma eventual_all {I Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {l : Filter I} {P : I → Z → Prop}
    (h : ∀ z, ∀ᶠ w : I × Z in l ×ˢ 𝓝 z, P w.1 w.2) :
    ∀ᶠ i in l, ∀ z, P i z := by
  have e : ∀ᶠ w : I × Z in l ×ˢ (𝓝ˢ Set.univ), P w.1 w.2 :=
    isCompact_univ.mem_prod_nhdsSet_of_forall fun z _ => h z
  exact e.curry.mono fun _ hz z => hz.self_of_nhdsSet z (Set.mem_univ z)

lemma flat_tendsto {I : Type*} {l : Filter I} {F : I → X → ℂ} {g : X → ℂ}
    (hc : ∀ i, Continuous (F i)) (hg : Continuous g)
    (h : ∀ x, Tendsto (fun z => F z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (g x))) :
    Tendsto (fun i => flat X (F i)) l (𝓝 (flat X g)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have e : ∀ᶠ i in l, ∀ x, dist (F i x) (g x) ≤ ε/2 := by
    apply eventual_all
    intro x
    have t := (h x).dist ((hg.tendsto x).comp tendsto_snd)
    rw [dist_self] at t
    exact t.eventually (ge_mem_nhds (half_pos he))
  filter_upwards [e] with i hi
  have z := flat_bound.dist (hc i) hg (half_pos he).le (fun x _ => hi x)
  rw [one_mul] at z
  exact z.trans_lt (half_lt_self he)

end Pad

end OAI.NumberTheory.RankCircuits.LT
