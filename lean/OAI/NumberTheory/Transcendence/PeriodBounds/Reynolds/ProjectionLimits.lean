module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds.PermutationAverages
import OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds.Orbit

/-!
Replica permutation averaging (*Arithmetic estimates* §D.5).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds

open OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology SurfaceEnergy
open scoped Classical
open OAI.NumberTheory.Transcendence.Schanuel.Circuit

/-- cf. Arena.bary_pack (D.Averages); same argument. -/
lemma av_pack {R : Type*} [GateSystem R] {X : R → Type*}
    [Wires X] [∀ A, MetricSpace (X A)] [Nice X]
    [∀ A, Space (X A)] [∀ A, CompleteSpace (X A)]
    {A B : R} {I : Type*} [Finite I] [Nonempty I] (x : I → X A) (y : I → X B) :
    av (fun i => x i ⊠ y i) = av x ⊠ av y := by
  let f := fun p : WithLp 2 (X A × X B) => p.fst ⊠ p.snd
  have hf : Isometry f := .of_dist_eq fun _ _ =>
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      ((sq_pack ..).trans (prod_dist_sq ..).symm)
  have := isometry_av hf (fun i => WithLp.toLp 2 (x i, y i))
  rw [prod_av] at this
  exact this.symm

open Reel

variable {R : Type 1} [GateSystem R] [Coherent R]
variable {X : R → Type 1} [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [Nice X]
variable [∀ A, Nonempty (X A)]
variable {A B C D : Reel R} {m k : ℕ}

private theorem antitone_calm (a : A.birth ≤ m) (b : B.birth ≤ m) :
    Antitone (calm (X := X) a b) := by
  apply antitone_nat_of_succ_le
  intro k x hx σ
  rw [← gyre_sunset]
  exact hx _

private theorem monotone_stagnant (a : A.birth ≤ m) (b : B.birth ≤ m) {n : ℕ} (h : m ≤ n) :
    stagnant (X := X) a b ⊆ stagnant (a.trans h) (b.trans h) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  exact Set.subset_iInter fun k x hx σ => by
    rw [← gyre_predawn a b]
    exact Set.mem_iInter.mp hx _ _

private theorem stagnant_put (a : A.birth ≤ m) (b : B.birth ≤ m)
      (u : X (A.obj m)) (v : Rep X B) :
    put a u ⊠ v ∈ stagnant a b := Set.mem_iInter.mpr fun k σ => by rw [gyre_pack, orbit_put]

private theorem inhabited_stagnant (a : A.birth ≤ m) (b : B.birth ≤ m) :
    (stagnant (X := X) a b).Nonempty :=
  ⟨_, stagnant_put a b (Classical.arbitrary _) (Classical.arbitrary _)⟩

variable [∀ A, Space (X A)]

private theorem closed_calm (a : A.birth ≤ m) (b : B.birth ≤ m) (k : ℕ) :
    IsClosed (calm (X := X) a b k) ∧ Geoconvex (calm (X := X) a b k) :=
  ⟨closed_fixed _ (isometry_gyre a b), convex_fixed _ (isometry_gyre a b)⟩

private theorem closed_stagnant (a : A.birth ≤ m) (b : B.birth ≤ m) :
    IsClosed (stagnant (X := X) a b) ∧ Geoconvex (stagnant (X := X) a b) :=
  ⟨isClosed_iInter (fun k => (closed_calm a b k).1),
    fun _ hx _ hy t => Set.mem_iInter.mpr fun k =>
      (closed_calm a b k).2 (Set.mem_iInter.mp hx k) (Set.mem_iInter.mp hy k) t⟩

private theorem gust_projects (a : A.birth ≤ m) (b : B.birth ≤ m) (k : ℕ) (x : Rep X (A ◇ B)) :
    Projects (calm a b k) x (gust a b k x) :=
  orbit_projects _ (isometry_gyre a b) (gyre_mul a b) x

private theorem still_projects (a : A.birth ≤ m) (b : B.birth ≤ m) (x : Rep X (A ◇ B)) :
    Projects (stagnant a b) x (still a b x) :=
  (closed_stagnant a b).2.projects (closed_stagnant a b).1.isComplete
    (inhabited_stagnant a b) x

private theorem tendsto_gust (a : A.birth ≤ m) (b : B.birth ≤ m) (x : Rep X (A ◇ B)) :
    Tendsto (fun k => gust a b k x) atTop (𝓝 (still a b x)) := by
  exact (tendsto_project_iInter (antitone_calm a b)
    (fun k => (closed_calm a b k).1.isComplete)
    (fun k => (closed_calm a b k).2) (inhabited_stagnant a b) x).congr
      (fun k => (eq_project (gust_projects a b k x)).symm)

private theorem gust_mem (a : A.birth ≤ m) (b : B.birth ≤ m) {k : ℕ}
      {s : Set (Rep X (A ◇ B))} (hc : IsClosed s) (hg : Geoconvex s)
      {x} (h : ∀ σ : Equiv.Perm (Sun k), gyre a b σ x ∈ s) :
    gust a b k x ∈ s :=
  av_mem hc hg h

private theorem still_mem (a : A.birth ≤ m) (b : B.birth ≤ m)
      {s : Set (Rep X (A ◇ B))} (hc : IsClosed s) (hg : Geoconvex s)
      {x} (h : ∀ k (σ : Equiv.Perm (Sun k)), gyre a b σ x ∈ s) :
    still a b x ∈ s :=
  hc.mem_of_tendsto (tendsto_gust a b x) (.of_forall fun k => gust_mem a b hc hg (h k))

private theorem parallel_gust (a : A.birth ≤ m) (b : B.birth ≤ m)
      (ℓ : Line (Rep X (A ◇ B))) (h : ∀ t, ℓ t ∈ stagnant a b) {x} (hx : x ∈ ℓ.parallel) :
    (∀ k (σ : Equiv.Perm (Sun k)), gyre a b σ x ∈ ℓ.parallel) ∧
    (∀ k, Projects (calm a b k ∩ ℓ.parallel) x (gust a b k x)) ∧
    Projects (stagnant a b ∩ ℓ.parallel) x (still a b x) := by
  have he (k) (σ : Equiv.Perm (Sun k)) : gyre a b σ x ∈ ℓ.parallel := by
    have hh : ℓ.map (isometry_gyre a b σ) = ℓ := by
      ext t
      exact Set.mem_iInter.mp (h t) k σ
    rwa [← hh, ℓ.map_mem_parallel]
  refine ⟨he, fun k => ?_, ?_⟩
  · have p := gust_projects a b k x
    exact ⟨⟨p.mem, gust_mem a b ℓ.isClosed_parallel ℓ.geoconvex_parallel (he k)⟩,
      fun _ hy => p.sq_le hy.1⟩
  · have p := still_projects a b x
    exact ⟨⟨p.mem, still_mem a b ℓ.isClosed_parallel ℓ.geoconvex_parallel he⟩,
      fun _ hy => p.sq_le hy.1⟩

private theorem gust_weave (a : A.birth ≤ m) (b : B.birth ≤ m) (c : C.birth ≤ m) (d : D.birth ≤ m) (k : ℕ)
      (x : Rep X (A ◇ B)) (y : Rep X (C ◇ D)) :
    gust (both a c) (both b d) k (run weaveG (x ⊠ y)) =
      run weaveG (gust a b k x ⊠ gust c d k y) := by
  unfold gust
  simp only [gyre_weave a b (c := c) (d := d), ← av_pack]
  exact (isometry_av (isometry_run _) _).symm

private theorem still_weave (a : A.birth ≤ m) (b : B.birth ≤ m) (c : C.birth ≤ m) (d : D.birth ≤ m)
      (x : Rep X (A ◇ B)) (y : Rep X (C ◇ D)) :
    still (both a c) (both b d) (run weaveG (x ⊠ y)) =
      run weaveG (still a b x ⊠ still c d y) := by
  refine tendsto_nhds_unique (tendsto_gust ..) ?_
  simp_rw [gust_weave a b c d]
  exact ((continuous_run weaveG).tendsto _).comp
    ((continuous_pack.tendsto _).comp ((tendsto_gust a b x).prodMk_nhds (tendsto_gust c d y)))

variable [Saturated X]

private theorem split_stagnant (a : A.birth ≤ m) (b : B.birth ≤ m) :
    stagnant (X := X) a b ⊆ Split.products := by
  intro x hx
  exact (turn_criterion (tendsto_atTop_mono (fun k => Nat.le_add_left k m) tendsto_id)
    (fun k => ahead a k) (fun k => ahead b k) x).mp
      (tendsto_const_nhds.congr fun k => by
        rw [← gyre_sunflip a b, Set.mem_iInter.mp hx _ (sunflip k)])

private theorem switch_stagnant (a : A.birth ≤ m) (b : B.birth ≤ m) {x : Rep X (A ◇ B)}
      (hx : x ∈ stagnant a b) :
    run switchG (x ⊠ x) = x ⊠ x := by
  obtain ⟨p, q, rfl⟩ := split_stagnant a b hx
  rw [switchG, run_seq, run_swap, diagonal_cross]

private theorem tendsto_still {f : ℕ → ℕ} (hf : Tendsto f atTop atTop)
      (a : ∀ i, A.birth ≤ f i) (b : ∀ i, B.birth ≤ f i) (x : Rep X (A ◇ B)) :
    Tendsto (fun i => still (a i) (b i) x) atTop (𝓝 (Split.part x)) := by
  have p := Split.projection x
  obtain ⟨u,v,h⟩ := p.mem
  let g (i : ℕ) := put (a i) (render u (f i)) ⊠ v
  have hg : Tendsto g atTop (𝓝 (Split.part x)) := by
    rw [h]
    exact (((isometry_pack_right v).continuous.tendsto u).comp
      ((model_render u).tendsto.comp hf)).congr fun i => congrArg (· ⊠ v) (place_of_le (a i) _)
  have hl := (((tendsto_const_nhds (x := x)).dist hg).pow 2).sub_const (dist x (Split.part x) ^ 2)
  rw [sub_self] at hl
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (Real.sqrt_zero ▸ hl.sqrt)
  refine Real.le_sqrt_of_sq_le ?_
  have q := still_projects (a i) (b i) x
  rw [dist_comm, le_sub_iff_add_le']
  exact (p.sq_le (split_stagnant _ _ q.mem)).trans
    (pow_le_pow_left₀ dist_nonneg (q.dist_le (stagnant_put _ _ _ _)) _)

theorem FourierGates.of_prerequisites : FourierGates where
  law _ := {
    closed_calm := closed_calm
    closed_stagnant := closed_stagnant
    antitone_calm := antitone_calm
    monotone_stagnant := monotone_stagnant
    stagnant_put := stagnant_put
    split_stagnant := split_stagnant
    switch_stagnant := switch_stagnant
    gust_projects := gust_projects
    still_projects := still_projects
    tendsto_gust := tendsto_gust
    tendsto_still := tendsto_still
    gust_mem := gust_mem
    still_mem := still_mem
    parallel_gust := parallel_gust
    gust_weave := gust_weave
    still_weave := still_weave
  }

end OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds
