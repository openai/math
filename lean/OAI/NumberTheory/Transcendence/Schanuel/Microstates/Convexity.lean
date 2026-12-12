module

public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Tightness
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Ultralimit

/-!
# Convexity of tight states

The tight states form a closed subset of the ultralimit, stable under
geodesics and disk interpolation. They inherit completeness and the CAT(0)
inequality.
-/

@[expose] public noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit CAT Filter
open scoped Topology unitInterval

namespace Microstates
open StateSpace

section WMaps

variable {A : StateSpace} {X Y : Type}

lemma wMap_pack_left (x : A X) : WMap (fun y : A Y => x ⊠ y) where
  continuous := (isometry_pack_left _).continuous
  map u v h := by
    simpa only [wCenter_const] using PreservesInterpolation.wMap_pack.map (ContinuousMap.const _ x) u v h

lemma wMap_pack_right (y : A Y) : WMap (fun x : A X => x ⊠ y) where
  continuous := (isometry_pack_right _).continuous
  map u v h := by
    simpa only [wCenter_const] using PreservesInterpolation.wMap_pack.map u (ContinuousMap.const _ y) v h

end WMaps

section Stable

variable {X Y : Type 1}
  [MetricSpace X] [Space X] [WSpace X]
  [MetricSpace Y] [Space Y] [WSpace Y]

private def Stable (s : Set X) : Prop := Geoconvex s ∧ WClosed s ∧ IsClosed s

private lemma Stable.inter {s t : Set X} (h : Stable s) (k : Stable t) : Stable (s ∩ t) :=
  ⟨h.1.inter k.1,
    fun a ha => ⟨h.2.1 a (fun z => (ha z).1), k.2.1 a (fun z => (ha z).2)⟩,
    h.2.2.inter k.2.2⟩

private lemma Stable.iInter {ι : Sort*} {s : ι → Set X} (h : ∀ i, Stable (s i)) :
    Stable (⋂ i, s i) :=
  ⟨Geoconvex.iInter fun i => (h i).1,
    fun a ha => Set.mem_iInter.mpr fun i =>
      (h i).2.1 a (fun z => Set.mem_iInter.mp (ha z) i),
    isClosed_iInter fun i => (h i).2.2⟩

private lemma stable_dist {f g : X → Y} (if' : Isometry f) (ig : Isometry g)
    (wf : WMap f) (wg : WMap g) (ε : ℝ) :
    Stable {x | dist (f x) (g x) ≤ ε} := by
  refine ⟨?_, ?_, isClosed_le (wf.continuous.dist wg.continuous) continuous_const⟩
  · intro a ha b hb t
    simp only [Set.mem_ofPred_eq, if'.map_chord, ig.map_chord]
    exact (dist_chord_le ..).trans
      ((add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr t.2.2))
        (mul_le_mul_of_nonneg_left hb t.2.1)).trans (le_of_eq (by ring)))
  · intro a ha
    let fa : C(Circle, Y) := ⟨_, wf.continuous.comp a.continuous⟩
    let ga : C(Circle, Y) := ⟨_, wg.continuous.comp a.continuous⟩
    have hk := lipschitz_wCenter.dist_le_mul fa ga
    rw [NNReal.coe_one, one_mul] at hk
    simp only [Set.mem_ofPred_eq, wf.map a fa (fun _ => rfl), wg.map a ga (fun _ => rfl)]
    exact hk.trans ((ContinuousMap.dist_le
      (le_trans dist_nonneg (ha 1))).mpr ha)
end Stable

variable (d : Microstates) {ι : Type} [Finite ι]

private lemma stable_probe (n t : ℕ) (ε : ℝ) :
    Stable {x : d.A (Board n ι) | d.lowTest t x ≤ ε ∧ d.highTest t x ≤ ε} := by
  refine Stable.inter (s := {x | d.lowTest t x ≤ ε}) (t := {x | d.highTest t x ≤ ε}) ?_ ?_
  · exact stable_dist ((isometry_run (shear (tiny n t ι))).comp (isometry_pack_left (d.cold _)))
      (isometry_pack_left (d.cold _)) ((PreservesInterpolation.wMap_run _).comp (wMap_pack_left _))
      (wMap_pack_left _) ε
  · exact stable_dist
      ((isometry_run (shear (coarse n t ι))).comp (isometry_pack_right (d.hot _)))
      (isometry_pack_right (d.hot _)) ((PreservesInterpolation.wMap_run _).comp (wMap_pack_right _))
      (wMap_pack_right _) ε

private lemma stable_limSet {s : ∀ n, Set (d.A (Board n ι))} (hs : ∀ n, Stable (s n)) :
    Stable (UL.limSet s : Set (d.Ambient ι)) :=
  have h := Eventually.of_forall (f := filt) (fun n => (hs n).1)
  ⟨UL.geoconvex_limSet h, UL.wClosed_limSet h (.of_forall fun n => (hs n).2.1),
    UL.isClosed_limSet _⟩

private lemma tightSet_eq :
    d.tightSet ι = UL.limSet (fun _ => {x | d.Capped x}) ∩
      ⋂ t, ⋂ (_ : Probe t), ⋂ ε, ⋂ (_ : 0 < ε),
        UL.limSet (fun n => {x | d.lowTest (t n) x ≤ ε ∧ d.highTest (t n) x ≤ ε}) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iInter]
  constructor
  · rintro ⟨f, hf, hf'⟩
    refine ⟨⟨_, hf, hf'.caps⟩, fun t ht ε hε => ⟨_, hf, ?_⟩⟩
    filter_upwards [(hf'.tight.low ht).eventually_lt_const hε,
      (hf'.tight.high ht).eventually_lt_const hε] with n hl hh
    exact ⟨hl.le, hh.le⟩
  · rintro ⟨⟨f, hf, hcap⟩, h⟩
    have main (t) (ht : Probe t) (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ n in filt, d.lowTest (t n) (f n) < ε ∧ d.highTest (t n) (f n) < ε := by
      obtain ⟨g, hg, hg'⟩ := h t ht (ε/2) (half_pos hε)
      filter_upwards [hg', ((hf.eq_iff hg).mp rfl).eventually_lt_const
        (show 0 < ε/4 by positivity)] with n hs he
      obtain ⟨a,b⟩ := hs
      exact ⟨lt_of_le_of_lt (lowTest_le _ _ _ (g n)) (by linarith only [a, he]),
        lt_of_le_of_lt (highTest_le _ _ _ (g n)) (by linarith only [b, he])⟩
    exact ⟨_, hf, hf.bounded, hcap,
      (fun {t} ht => tendsto_order.2
        ⟨fun _ hb => .of_forall fun _ => hb.trans_le (lowTest_nonneg ..),
          fun ε hε => (main t ht ε hε).mono fun _ h => h.1⟩),
      (fun {t} ht => tendsto_order.2
        ⟨fun _ hb => .of_forall fun _ => hb.trans_le (highTest_nonneg ..),
          fun ε hε => (main t ht ε hε).mono fun _ h => h.2⟩)⟩

section
variable [StateSpace.Facts]

omit [Finite ι] in
private lemma stable_caps (n) : Stable {x : d.A (Board n ι) | d.Capped x} :=
  ⟨fun _ ha _ hb t => Caps.chord ha hb t, caps_wCenter, isClosed_caps _ _⟩

private lemma stable_tightSet : Stable (d.tightSet ι) := by
  rw [tightSet_eq]
  exact Stable.inter (stable_limSet d (stable_caps d)) (Stable.iInter fun _ =>
    Stable.iInter fun _ => Stable.iInter fun _ => Stable.iInter fun _ =>
      stable_limSet d (fun _ => stable_probe ..))

lemma geoconvex_tightSet : Geoconvex (d.tightSet ι) := (stable_tightSet d).1
lemma wClosed_tightSet : WClosed (d.tightSet ι) := (stable_tightSet d).2.1
lemma isClosed_tightSet : IsClosed (d.tightSet ι) := (stable_tightSet d).2.2

instance : CompleteSpace (d.Pad ι) := (isClosed_tightSet d).completeSpace_coe
instance : Space (d.Pad ι) := (geoconvex_tightSet d).space
instance : WSpace (d.Pad ι) := (wClosed_tightSet d).space
instance : DiskSpace (d.Pad ι) := (wClosed_tightSet d).disk

variable {d}

lemma Pad.wMap_val : WMap (Pad.val (d := d) (ι := ι)) :=
  (wClosed_tightSet d).wMap_val

lemma Pad.val_chord (x y : d.Pad ι) (t : I) :
    (chord x y t).val = chord x.val y.val t :=
  Pad.isometry_val.map_chord x y t

lemma Realizes.chord {f g : d.Series ι} {x y : d.Pad ι}
    (hx : Realizes f x) (hy : Realizes g y) (t : I) :
    Realizes (fun n => chord (f n) (g n) t) (chord x y t) := by
  rw [Realizes, Pad.val_chord]
  exact UL.Lim.chord hx hy tendsto_const_nhds
end

variable {d}

/-- Continuous convergence test formulation. -/
def RealizesC {K : Type*} [TopologicalSpace K]
    (f : ∀ n, C(K, d.A (Board n ι))) (x : C(K, d.Pad ι)) : Prop :=
  ∀ ⦃s : ℕ → K⦄ ⦃t⦄, Tendsto s filt (𝓝 t) → Realizes (fun n => f n (s n)) (x t)

section
variable [StateSpace.Facts]

lemma RealizesC.wCenter {f : ∀ n, C(Circle, d.A (Board n ι))} {x : C(Circle, d.Pad ι)}
    (h : RealizesC f x) :
    Realizes (fun n => wCenter (f n)) (wCenter x) := by
  let v : C(Circle, d.Ambient ι) := ⟨_, Pad.continuous_val.comp x.continuous⟩
  rw [Realizes, Pad.wMap_val.map x v (fun _ => rfl)]
  exact UL.LimC.wCenter h

lemma exists_realizesC_caps {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (x : C(K, d.Pad ι)) :
    ∃ f, RealizesC f x ∧ ∀ᶠ n in filt, ∀ t, d.Capped (f n t) := by
  let v : C(K, d.Ambient ι) := ⟨_, Pad.continuous_val.comp x.continuous⟩
  exact UL.exists_limC_mem (.of_forall fun n => (stable_caps d n).1) v (fun t =>
    ⟨_, (x t).realizes, (x t).fine.caps⟩)

end

lemma exists_realizesC {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (x : C(K, d.Pad ι)) : ∃ f, RealizesC f x :=
  UL.exists_limC ⟨_, Pad.continuous_val.comp x.continuous⟩

variable (d) {p q n r : ℕ}

lemma wMap_extendDigits (h : n = p+r+q) : WMap (d.extendDigits (ι := ι) p q h) :=
  (PreservesInterpolation.wMap_run _).comp ((wMap_pack_right _).comp
    ((PreservesInterpolation.wMap_run _).comp (wMap_pack_left _)))

lemma wMap_grow (r n) : WMap (fun x : d.A (Board r ι) => d.grow x n) := by
  by_cases h : r ≤ n
  · simpa only [grow_eq _ h] using (d.wMap_extendDigits (ι := ι) (p := n-r) (q := n-r)
      (r := r+r) (n := n+n) (by omega))
  · simp only [grow, dite_eq_right h]
    refine ⟨continuous_const, fun a b hb => ?_⟩
    have e : ContinuousMap.const _ (d.step ι n) = b := ContinuousMap.ext hb
    rw [← e, wCenter_const]

lemma wMap_embed : WMap (d.embed (r := r) (ι := ι)) := by
  refine ⟨d.isometry_embed.continuous, fun a b hab => ?_⟩
  let v (n) : C(Circle, d.A (Board n ι)) :=
    ⟨_, (d.wMap_grow r n).continuous.comp a.continuous⟩
  have h : UL.LimC (fun n => v n) b := by
    intro s t ht
    rw [← hab]
    apply (d.lim_embed _).congr_dist
    have h := tendsto_const_nhds (x := a t) |>.dist ((a.continuous.tendsto t).comp ht)
    rw [dist_self] at h
    exact h.congr' ((eventually_large r).mono fun _ h => (d.dist_grow h ..).symm)
  exact ((d.lim_embed _).congr
    (.of_forall fun n => (d.wMap_grow r n).map a (v n) (fun _ => rfl))).unique h.wCenter

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel
