module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.PointedUltralimit
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.DoublingTrajectories
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Subfamily

/-!
# Rep: Replica stabilization as closure of seeds inside a pointed ultralimit

For any register Reel, complete the doubling-isometric system with distance
back in its original units divided by the square root of the number
of replicas (a late-born block also uses these same units). Realizing the
completion in the ultralimit makes further structure easier to transfer.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology

variable {R : Type 1} [GateSystem R] [Coherent R]
variable {X : R → Type 1} [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [Nice X] [∀ A, Nonempty (X A)]
variable {A B : Reel R}

namespace Reel

abbrev mist (X : R → Type 1) [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] :
    WireLimit (fun _ : ℕ => R) where
  U := hyperfilter ℕ
  c n := ⟨shrink n, shrink_pos n⟩
  X _ := X

variable (X)

/-- An auxiliary choice of seed for purposes of embedding into ultralimits. -/
def basis (A : Reel R) : ∀ n, X (A.obj n) :=
  plant (le_refl A.birth) Classical.ofNonempty

omit [Coherent R] [∀ A, MetricSpace (X A)] [IsometricGates X] [Nice X] in
lemma seed_basis (A : Reel R) : Seed (A.basis X) :=
  (grows_plant ..).seed

abbrev idx (A : Reel R) : (mist X).Reg := ⟨A.obj,A.basis X⟩

variable {X} {x y : ∀ n, X (A.obj n)}

omit [Coherent R] in
lemma Seed.bounded (t : Seed x) : (mist X).Bounded (A.idx X) x := by
  obtain ⟨d,h⟩ := t.dist (A.seed_basis X)
  exact ⟨d,(h.filter_mono Nat.hyperfilter_le_atTop).mono fun _ e => e.le⟩

variable (X)
abbrev idxArrow (g : A ⇝ B) : A.idx X ⇝ B.idx X :=
  ⟨g.g, ((A.seed_basis X).run g).bounded⟩

/-- Pointwise wires, distances shrunk. Transport from WireLimit.Stage.
For products the base may mismatch but these are the same wires definitionally. -/
abbrev ModelSequence (i : ℕ) (A : Reel R) :=
  (mist X).Stage i (A.idx X)

variable {X}
instance shrink_fact (i : ℕ) : Fact (0 < shrink i) := ⟨shrink_pos i⟩

instance {i : ℕ} : Wires (ModelSequence X i) where
  pack := pack (X := (mist X).Stage i)
  run g := run (X := (mist X).Stage i) (idxArrow X g)
  vac := vac (X := (mist X).Stage i)
  run_id := run_id (X := (mist X).Stage i)
  run_inv g := run_inv (X := (mist X).Stage i) (idxArrow X g)
  run_inv' g := run_inv' (X := (mist X).Stage i) (idxArrow X g)
  run_seq g h := run_seq (X := (mist X).Stage i) (idxArrow X g) (idxArrow X h)
  run_par g h := run_par (X := (mist X).Stage i) (idxArrow X g) (idxArrow X h)
  run_swap := run_swap (X := (mist X).Stage i)
  run_assoc := run_assoc (X := (mist X).Stage i)
  run_left := run_left (X := (mist X).Stage i)
  run_right := run_right (X := (mist X).Stage i)

instance {i : ℕ} : IsometricGates (ModelSequence X i) where
  dist_run g := dist_run (X := (mist X).Stage i) (idxArrow X g)
  dist_pack_right := dist_pack_right (X := (mist X).Stage i)

instance {i : ℕ} : Nice (ModelSequence X i) where
  sq_pack := sq_pack (X := (mist X).Stage i)

instance {i : ℕ} [∀ A, WSpace (X A)] [PreservesInterpolation X] : PreservesInterpolation (ModelSequence X i) where
  wMap_run g := PreservesInterpolation.wMap_run (X := (mist X).Stage i) (idxArrow X g)
  wMap_pack := PreservesInterpolation.wMap_pack (X := (mist X).Stage i)

variable (X)
abbrev frame (A : Reel R) (i : ℕ) : ModelSequence X i A := (mist X).base (A.idx X) i

instance : Pointed (mist X).U (ModelSequence X) (frame X) where
  run_near g := (idxArrow X g).bound
  pack_near A B := ((A.seed_basis X).pack (B.seed_basis X)).bounded
  vac_near := (seed_vac (X := X)).bounded

abbrev Air := Tangent (mist X).U (ModelSequence X) (frame X)

def early (A : Reel R) : Set (Air X A) :=
  {p | ∃ x : ∀ n, X (A.obj n), Seed (A := A) x ∧ UL.Lim (X := fun i => ModelSequence X i A) (fun n => SurfaceEnergy.Zoom.mk (x n)) p}

def germination : Subfamily (Air X) where
  carrier A := closure (A.early X)
  run_mem g p h := by
    revert p
    apply Set.MapsTo.closure _ (continuous_run g)
    rintro p ⟨x,t,h⟩
    exact ⟨_,t.run g,by exact (h.run (o := frame X) g : _)⟩
  pack_mem {A B} {p q} h k := by
    have hp : (p,q) ∈ closure (A.early X ×ˢ B.early X) := by rw [closure_prod_eq]; exact ⟨h,k⟩
    refine Set.MapsTo.closure ?_ continuous_pack hp
    rintro _ ⟨⟨x,t,h⟩,⟨y,u,k⟩⟩
    exact ⟨_,t.pack u,by exact (h.pack (o := frame X) (A := A) (B := B) k : _)⟩
  vac_mem := subset_closure ⟨_,seed_vac (X := X), UL.lim_vac (X := ModelSequence X)⟩

end Reel

variable (X) in
/-- Replica-stabilized system. -/
def Rep := (Reel.germination X).obj

instance : Wires (Rep X) := by unfold Rep; infer_instance
instance : MetricSpace (Rep X A) := by unfold Rep; infer_instance
instance : IsometricGates (Rep X) := inferInstanceAs (IsometricGates (Reel.germination X).obj)
instance : Nice (Rep X) := inferInstanceAs (Nice (Reel.germination X).obj)
instance : CompleteSpace (Rep X A) :=
  (isClosed_closure (s := A.early X)).completeSpace_coe

namespace Reel

variable {x y : ∀ n, X (A.obj n)}

def Seed.point (t : Seed x) : Rep X A :=
  ⟨t.bounded.pt, subset_closure ⟨x,t,t.bounded.lim_pt⟩⟩

lemma Seed.lim (t : Seed x) : UL.Lim (X := fun i => ModelSequence X i A) (fun n => SurfaceEnergy.Zoom.mk (x n)) t.point.val := t.bounded.lim_pt

instance : Nonempty (Rep X A) := ⟨(A.seed_basis X).point⟩

lemma Seed.dist_point (t : Seed x) (u : Seed y) :
    ∀ᶠ n in atTop, shrink n * Dist.dist (x n) (y n) = Dist.dist t.point u.point := by
  obtain ⟨d,h⟩ := t.dist u
  have hd : Dist.dist t.point u.point = d := tendsto_nhds_unique (t.lim.dist u.lim)
    (tendsto_const_nhds.congr' <| (h.filter_mono Nat.hyperfilter_le_atTop).mono fun _ e => e.symm)
  rw [hd]
  exact h

variable {m : ℕ}

lemma Grows.dist_point (t : Grows x m) (u : Grows y m) :
    Dist.dist t.seed.point u.seed.point = shrink m * Dist.dist (x m) (y m) := by
  obtain ⟨_,eq,e⟩ := ((t.seed.dist_point u.seed).and (eventually_ge_atTop m)).exists
  exact eq.symm.trans (t.dist u e)

lemma Seed.point_pack (t : Seed x) {z : ∀ n, X (B.obj n)} (u : Seed z) :
    (t.pack u).point = t.point ⊠ u.point :=
  Subtype.ext ((t.pack u).lim.unique <| (t.lim.pack (o := frame X) (A := A) (B := B) u.lim : _))

lemma Seed.point_run (t : Seed x) (g : A ⇝ B) :
    (t.run g).point = OAI.NumberTheory.Transcendence.Schanuel.Circuit.run g t.point :=
  Subtype.ext ((t.run g).lim.unique <| (t.lim.run (o := frame X) g : _))

lemma approx_point (p : Rep X A) {ε : ℝ} (h : 0 < ε) :
    ∃ x, ∃ t : Seed x, dist p t.point < ε := by
  obtain ⟨q,⟨x,t,l⟩,d⟩ := Metric.mem_closure_iff.mp
    (show p.val ∈ closure (A.early X) from p.property) ε h
  rw [l.unique t.lim] at d
  exact ⟨x,t,d⟩

/-- Inclusion at any stage from birth. -/
def put (a : A.birth ≤ m) (x : X (A.obj m)) : Rep X A :=
  (grows_plant a x).seed.point

@[simp] lemma dist_put (a : A.birth ≤ m) (x y : X (A.obj m)) :
    dist (put a x) (put a y) = shrink m * dist x y := by
  simp [put, (grows_plant a x).dist_point (grows_plant a y), plant_self]

lemma Grows.put (t : Grows x m) : Reel.put t.birth (x m) = t.seed.point := by
  apply dist_eq_zero.mp
  simp [Reel.put, (grows_plant t.birth (x m)).dist_point t, plant_self]

end Reel

end OAI.NumberTheory.Transcendence.PeriodBounds
