module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.LimitGeometry
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Interpolation
import OAI.NumberTheory.Transcendence.Schanuel.CAT.LoopApprox

/-!
# Lifting continuous families; center commutes with ultralimits
-/

@[expose] public section
noncomputable section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT

open Set Metric Real Filter
open scoped Topology unitInterval

namespace UL

open MeasureTheory

variable {ι : Type*} {U : Ultrafilter ι}
    {X : ι → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}

section Estimate

variable [∀ i, WSpace (X i)]
  {a b : C(Circle, UL U o)} {u v : ∀ i, C(Circle, X i)}

omit [∀ i, WSpace (X i)] in
lemma loop_integral_tendsto (h : LimC (fun i => u i) a) (h' : LimC (fun i => v i) b) :
    Tendsto (fun i => ∫ z, dist (u i z) (v i z) ∂circleMeasure) U
      (𝓝 (∫ z, dist (a z) (b z) ∂circleMeasure)) := by
  have hd := h.tendstoUniformly_dist h' a.continuous b.continuous
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp hd _ (half_pos hε)] with i hi
  rw [dist_comm, dist_eq_norm_sub,
    ← integral_sub (loop_integrable (a.continuous.dist b.continuous))
      (loop_integrable ((u i).continuous.dist (v i).continuous))]
  exact (norm_integral_le_of_norm_le_const (C := ε / 2) (.of_forall fun z =>
    by rw [← dist_eq_norm_sub]; exact (hi z).le)).trans_lt (by simpa using half_lt_self hε)

lemma near_wCenter (h : LimC (fun i => u i) a) :
    Near U (fun i => wCenter (u i)) o :=
  Near.of_le_tendsto (loop_integral_tendsto h
    (v := fun i => ContinuousMap.const _ (o i))
    (b := ContinuousMap.const _ (base U o)) lim_base.limC_const)
    (.of_forall fun _ => wCenter_dist_le ..)

lemma estimate_wCenter (h : LimC (fun i => u i) a) (h' : LimC (fun i => v i) b)
    {p p' : UL U o} (hp : Lim (fun i => wCenter (u i)) p)
    (hp' : Lim (fun i => wCenter (v i)) p') :
    dist p p' ≤ ∫ z, dist (a z) (b z) ∂circleMeasure :=
  le_of_tendsto_of_tendsto' (hp.dist hp') (loop_integral_tendsto h h')
    fun _ => dist_wCenter_le ..

end Estimate

variable [Free U] [∀ i, Space (X i)]

section

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

theorem exists_limC_mem {s : ∀ i, Set (X i)} (hs : ∀ᶠ i in (U : Filter ι), Geoconvex (s i))
    (a : C(K, UL U o)) (ha : ∀ t, a t ∈ limSet s) :
    ∃ x : ∀ i, C(K, X i), LimC (fun i => x i) a ∧
      ∀ᶠ i in (U : Filter ι), ∀ t, x i t ∈ s i := by
  cases isEmpty_or_nonempty K
  · exact ⟨fun i => ContinuousMap.const _ (o i),
      fun _ t => isEmptyElim t, .of_forall fun _ t => isEmptyElim t⟩
  refine patch_closed ?_ (isClosed_liftable (fun i => {f | ∀ t, f t ∈ s i})) a ?_
  · rintro u ⟨x, hx, hx'⟩ v ⟨y, hy, hy'⟩ t
    refine ⟨fun i => patch (x i) (y i) t,
      (fun _ k hk => (hx hk).chord (hy hk) ((t.continuous.tendsto k).comp hk)), ?_⟩
    filter_upwards [hs, hx', hy'] with _ h hx' hy'
    exact fun k => h (hx' k) (hy' k) _
  · intro t
    obtain ⟨x, hx, hS⟩ := ha t
    exact ⟨fun i => ContinuousMap.const _ (x i), hx.limC_const,
      hS.mono fun _ hi _ => hi⟩

theorem exists_limC (a : C(K, UL U o)) :
    ∃ x : ∀ i, C(K, X i), LimC (fun i => x i) a := by
  obtain ⟨x, hx, -⟩ := exists_limC_mem (.of_forall fun _ => Geoconvex.univ) a
    (fun t => ⟨_, (a t).lim_rep, .of_forall fun _ => mem_univ _⟩)
  exact ⟨x, hx⟩

end

variable [∀ i, WSpace (X i)]

lemma exists_center (a : C(Circle, UL U o)) :
    ∃ p : UL U o, ∀ u : ∀ i, C(Circle, X i), LimC (fun i => u i) a →
      Lim (fun i => wCenter (u i)) p := by
  obtain ⟨v, hv⟩ := exists_limC a
  obtain ⟨p, hp⟩ := (near_wCenter hv).lim
  refine ⟨p, fun u hu => ?_⟩
  obtain ⟨q, hq⟩ := (near_wCenter hu).lim
  have he : p = q := by
    simpa using estimate_wCenter hv hu hp hq
  rwa [he]

instance : WSpace (UL U o) where
  wCenter a := (exists_center a).choose
  wCenter_const p := by
    have h := (exists_center (ContinuousMap.const _ p)).choose_spec
      (fun i => ContinuousMap.const _ (p.rep i)) p.lim_rep.limC_const
    simp only [wCenter_const] at h
    exact h.unique p.lim_rep
  dist_wCenter_le a b := by
    obtain ⟨u, hu⟩ := exists_limC a
    obtain ⟨v, hv⟩ := exists_limC b
    exact estimate_wCenter hu hv
      ((exists_center a).choose_spec u hu) ((exists_center b).choose_spec v hv)

theorem LimC.wCenter {u : ∀ i, C(Circle, X i)} {a : C(Circle, UL U o)}
    (h : LimC (fun i => u i) a) :
    Lim (fun i => wCenter (u i)) (wCenter a) :=
  (exists_center a).choose_spec u h

theorem wClosed_limSet {s : ∀ i, Set (X i)}
    (hs : ∀ᶠ i in (U : Filter ι), Geoconvex (s i))
    (hw : ∀ᶠ i in (U : Filter ι), WClosed (s i)) :
    WClosed (limSet (U := U) (o := o) s) := by
  intro a ha
  obtain ⟨u, hu, hS⟩ := exists_limC_mem hs a ha
  exact ⟨_, hu.wCenter, (hw.and hS).mono fun _ h => h.1 _ h.2⟩

variable {Y Z : ι → Type*}
  [∀ i, MetricSpace (Y i)] [∀ i, Space (Y i)] [∀ i, WSpace (Y i)]
  [∀ i, MetricSpace (Z i)] [∀ i, Space (Z i)] [∀ i, WSpace (Z i)]
  {p : ∀ i, Y i} {q : ∀ i, Z i}

theorem wMap {f : ∀ i, X i → Y i} {g : UL U o → UL U p}
    (hf : ∀ i, WMap (f i)) (hc : Continuous g)
    (h : ∀ ⦃x a⦄, Lim x a → Lim (fun i => f i (x i)) (g a)) : WMap g := by
  refine ⟨hc, fun a b hab => ?_⟩
  obtain ⟨u, hu⟩ := exists_limC a
  let v (i) : C(Circle, Y i) := ⟨_, (hf i).continuous.comp (u i).continuous⟩
  have hv : LimC (fun i => v i) b := by
    intro s t ht
    rw [← hab]
    exact h (hu ht)
  exact ((h hu.wCenter).congr
    (.of_forall fun i => (hf i).map (u i) (v i) (fun _ => rfl))).unique hv.wCenter

theorem wMap₂ {f : ∀ i, X i → Y i → Z i} {g : UL U o → UL U p → UL U q}
    (hf : ∀ i, WMap₂ (f i)) (hc : Continuous (Function.uncurry g))
    (h : ∀ ⦃x y a b⦄, Lim x a → Lim y b →
      Lim (fun i => f i (x i) (y i)) (g a b)) : WMap₂ g := by
  refine ⟨hc, fun a b c hab => ?_⟩
  obtain ⟨u, hu⟩ := exists_limC a
  obtain ⟨v, hv⟩ := exists_limC b
  let w (i) : C(Circle, Z i) :=
    ⟨_, (hf i).continuous.comp ((u i).continuous.prodMk (v i).continuous)⟩
  have hw : LimC (fun i => w i) c := by
    intro s t ht
    rw [← hab]
    exact h (hu ht) (hv ht)
  exact ((h hu.wCenter hv.wCenter).congr
    (.of_forall fun i => (hf i).map (u i) (v i) (w i) (fun _ => rfl))).unique hw.wCenter

end UL
end OAI.NumberTheory.Transcendence.Schanuel.CAT
