module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.Replication
import OAI.NumberTheory.Transcendence.Schanuel.CAT.LoopApprox

/-!
# Disk interpolation for replicas

Approximate a loop by a loop placed at one stage (CAT patching criterion).
The limit-space W structure thus restricts to replicas, and to prove a map
out of replicas respects W centers we may test on stages.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Reel

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology

variable {R : Type 1} [GateSystem R] [Coherent R]
variable {X : R → Type 1} [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [Nice X] [∀ A, Nonempty (X A)]
variable {A B : Reel R}
variable {m n : ℕ}

lemma continuous_put (a : A.birth ≤ m) : Continuous (put (X := X) a) := by
  apply LipschitzWith.continuous (K := ⟨_,(shrink_pos m).le⟩)
  apply LipschitzWith.of_dist_le_mul
  exact fun _ _ => (dist_put a ..).le

lemma isometry_val : Isometry (fun x : Rep X A => x.val) :=
  Isometry.of_dist_eq fun _ _ => rfl

section
variable [∀ A, Space (X A)]
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Loops (or other families) placed eventually exactly. -/
def EventualRealization (A : Reel R) (K : Type*) [TopologicalSpace K] : Set C(K,Rep X A) :=
  {u | ∀ᶠ n in atTop, ∃ a, ∃ v : C(K,X (A.obj n)), ∀ z, put a (v z) = u z}

omit [∀ A, Space (X A)] [CompactSpace K] in
lemma Seed.shorts {x : ∀ n, X (A.obj n)} (s : Seed x) :
    ContinuousMap.const K s.point ∈ A.EventualRealization K :=
  s.eventually_grows.mono fun n h => ⟨h.birth, ContinuousMap.const K (x n), fun _ => h.put⟩

lemma dense_shorts : Dense (A.EventualRealization (X := X) K) := by
  refine fun f => patch_pointwise ?_ ⟨_,(A.seed_basis X).shorts⟩ f ?_
  · intro u hu v hv t
    simp only [EventualRealization, Set.mem_ofPred_eq] at *
    filter_upwards [hu,hv] with n h k
    obtain ⟨a,x,hx⟩ := h
    obtain ⟨_,y,hy⟩ := k
    exact ⟨a,patch x y t,fun z => by rw [patch_apply, patch_apply, put_chord, hx, hy]⟩
  · intro z ε h
    obtain ⟨_,s,d⟩ := approx_point (f z) h
    exact ⟨_,s.shorts,d⟩

end

section
variable [∀ A, WSpace (X A)] [PreservesInterpolation X]

omit [Coherent R] [IsometricGates X] [Nice X] [∀ A, Nonempty (X A)] in
lemma wMap_tick (a : A.birth ≤ m) : WMap (tick (X := X) a) := by
  have h := PreservesInterpolation.wMap_pack (X := X) (A := A.obj m) (B := A.obj m)
  have k : WMap (fun x : X (A.obj m) => x ⊠ x) :=
    ⟨h.continuous.comp (continuous_id.prodMk continuous_id), fun u v => h.map u u v⟩
  exact (PreservesInterpolation.wMap_run (A.next a)).comp k

omit [Coherent R] [IsometricGates X] [Nice X] in
lemma wMap_plant (a : A.birth ≤ m) (mn : m ≤ n) :
    WMap (fun x => plant (X := X) a x n) := by
  induction n, mn using Nat.le_induction with
  | base =>
      simp only [plant_self]
      exact ⟨continuous_id, fun u v h => congrArg wCenter (ContinuousMap.ext h)⟩
  | succ n mn ih =>
      have h (x : X (A.obj m)) :
          plant a x (n+1) = tick (a.trans mn) (plant a x n) :=
        ((grows_plant a x).mono mn).tick.symm
      simp only [h]
      exact (wMap_tick _).comp ih

variable [∀ A, Space (X A)]

lemma wMap_entry (a : A.birth ≤ m) : WMap (fun x => (put (X := X) a x).val) where
  continuous := isometry_val.continuous.comp (continuous_put a)
  map u v h := by
    have uT : ((mist X).U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
    let w (n : ℕ) : C(Circle,X (A.obj n)) :=
      if mn : m ≤ n then
        ⟨_, (wMap_plant a mn).continuous.comp u.continuous⟩
      else ContinuousMap.const _ Classical.ofNonempty
    have hw (n : ℕ) (mn : m ≤ n) (z) : w n z = plant a (u z) n := by
      simp only [w, dite_eq_left mn]; rfl
    have l (x : X (A.obj m)) : (mist X).Lim (A := A.idx X) (plant a x) (put a x).val :=
      (grows_plant a x).seed.lim
    have lw : (mist X).LimC (A := A.idx X) (fun n => w n) v := by
      intro s t ts
      rw [← h]
      apply (l (u t)).congr_dist
      have e := (u.continuous.tendsto t).comp ts
      have e' := ((tendsto_const_nhds (x := u t)).dist e).const_mul (shrink m)
      rw [dist_self,mul_zero] at e'
      apply e'.congr'
      filter_upwards [(eventually_ge_atTop m).filter_mono uT] with n mn
      change shrink m * dist (u t) (u (s n)) = shrink n * dist _ _
      rw [hw n mn, (grows_plant a _).dist (grows_plant a _) mn, plant_self, plant_self]
    apply (l (wCenter u)).unique
    exact lw.wCenter.congr ((eventually_ge_atTop m).filter_mono uT |>.mono fun n mn =>
      ((wMap_plant a mn).map u (w n) fun z => (hw n mn z).symm).symm)

def showreel (A : Reel R) : C(Rep X A,Air X A) :=
  ⟨_,isometry_val.continuous⟩

lemma center_mem (u : C(Circle,Rep X A)) :
    wCenter ((showreel A).comp u) ∈ closure (A.early X) := by
  have c : IsClosed {u : C(Circle,Rep X A) | wCenter ((showreel A).comp u) ∈ closure (A.early X)} :=
    isClosed_closure.preimage (by fun_prop)
  refine closure_minimal ?_ c (dense_shorts u)
  intro v hv
  simp only [EventualRealization,Set.mem_ofPred_eq] at hv ⊢
  obtain ⟨_,a,w,h⟩ := hv.exists
  rw [← (wMap_entry a).map w (A.showreel.comp v) (fun z => congrArg (showreel A) (h z))]
  exact (put a (wCenter w)).property

instance : Subfamily.Round (germination X) where
  closed _ := isClosed_closure
  geo A := A.geoconvex_early.closure
  wet A u h :=
    center_mem (A := A) ⟨fun z => ⟨u z,h z⟩, u.continuous.subtype_mk _⟩

instance : WSpace (Rep X A) :=
  inferInstanceAs (WSpace ((germination X).obj A))

instance : PreservesInterpolation (Rep X) :=
  inferInstanceAs (PreservesInterpolation (germination X).obj)

instance [∀ A, DiskSpace (X A)] : DiskSpace (Rep X A) :=
  inferInstanceAs (DiskSpace ((germination X).obj A))

lemma wMap_val : WMap (fun x : Rep X A => x.val) :=
  Subfamily.wMap_val

lemma wMap_put (a : A.birth ≤ n) : WMap (put (X := X) a) where
  continuous := continuous_put a
  map u v h := Subtype.ext ((wMap_entry a).map u ((showreel A).comp v) fun z =>
    congrArg (showreel A) (h z))

lemma wMap_of_put {Y : Type*} [MetricSpace Y] [WSpace Y] {f : Rep X A → Y}
    (c : Continuous f) (h : ∀ᶠ n in atTop, ∀ a : A.birth ≤ n, WMap (f ∘ put a)) :
    WMap f := by
  let g : C(Rep X A,Y) := ⟨f,c⟩
  refine ⟨c, fun u v e => ?_⟩
  rw [show v = g.comp u from ContinuousMap.ext fun z => (e z).symm]
  have cl : IsClosed {u : C(Circle,Rep X A) | f (wCenter u) = wCenter (g.comp u)} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ cl (dense_shorts u)
  intro v hv
  simp only [EventualRealization,Set.mem_ofPred_eq] at hv ⊢
  obtain ⟨_,hf,a,w,hw⟩ := (h.and hv).exists
  rw [← (wMap_put a).map w v hw]
  exact (hf a).map w _ fun z => congrArg g (hw z)

end

end OAI.NumberTheory.Transcendence.PeriodBounds.Reel
