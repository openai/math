module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.LaurentGraph
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.CollarJets

/-!
# Extra column: jet transpose, pole solutions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

open Real (exp log)
open MatrixApprox

open Line

variable [IsSurface S] {x : S} {z : ℂ}
variable {ι : Type} {P : ι → Port S} {s : Seed S ι} {i j : ι}
variable {t : Scope S} {f g h : S → ℂ} {L : Line S}
variable {p m n : ℕ}

def Scope.dual (t : Scope S) : Scope S :=
  ⟨dh t.height / t.frame, t.height⟩

lemma Scope.Ready.dual (ht : t.Ready s P) :
    t.dual.Ready (s.dual P) P :=
  ⟨fun _ hx => s.line.duality _ _ _ (ht.frame _ hx) (ht.coord _ hx), ht.coord⟩

/-- Extra columns. -/
def Seed.tide (s : Seed S ι) (P : ι → Port S) (t : Scope S) (p m : ℕ) (x : S) :
    Matrix (ι × Fin m) (Fin p) ℂ :=
  -(((s.dual P).jets P t.dual p m x).transpose.submatrix id Fin.rev)

/-- Their sections. -/
def Seed.surge (s : Seed S ι) (t : Scope S) (x : S) (k : Fin p) : S → ℂ :=
  s.line.spout t.height x t.frame k.rev.val

namespace Sound

variable [CompactSpace S] (H : Sound s P) (ht : t.Ready s P)

include H

lemma other : Sound (s.dual P) P := H.dual (s.duality P)

include ht

lemma surge (hx : x ∈ wet P) (k : Fin p) :
    s.line.Solves x (polarMono t.height t.frame x k.rev.val) (s.surge t x k) :=
  H.good.acyclic.spout (ht.coord x hx) (ht.frame x hx) k.rev.val

lemma surge_cf (hx : x ∈ wet P) (j : ι × Fin m) (k : Fin p) :
    s.C P j.1 j.2.val (s.surge t x k) = s.tide P t p m x j k := by
  simp only [Seed.tide, Matrix.neg_apply,Matrix.submatrix_apply,Matrix.transpose_apply,
    id_eq, Seed.jets,Matrix.of_apply]
  rw [← H.other.cf_jet ht.dual hx, ← add_eq_zero_iff_eq_neg, add_comm]
  exact s.line.duality.recip (ht.coord _ hx) (ht.frame _ hx) (H.chart j.1) (H.frame j.1)
    (fun he => (wet_ne hx _ he).elim) (H.surge ht hx k) (H.other.solves j.1 j.2.val)

lemma hol_tide (hx : x ∈ wet P) (j : ι × Fin m) (k : Fin p) :
    HolAt (fun y => s.tide P t p m y j k) x :=
  (H.other.hol_jet ht.dual hx k.rev.val j.1 j.2.val).neg

lemma tide_streak [Finite ι] {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ x ∈ wet P, ∀ p m : ℕ,
      MatSmall (C*p + ε*m) (s.tide P t p m x) := by
  obtain ⟨C,hC,h⟩ := H.other.streak ht.dual hε
  exact ⟨C,hC,fun x hx p m => ((h x hx p m).transpose.submatrix id Fin.rev).neg⟩

variable [DecidableEq ι]

omit ht in
lemma obst_graph (m n : ℕ) :
    s.obst P m n =
      ((s.dual P).graph P n m).transpose.submatrix id (Equiv.sumComm _ _) := by
  ext j k
  cases k with
  | inl i => exact (H.recip (s.duality P) j.1 i.1 j.2 i.2).symm
  | inr i =>
    simp [Seed.obst,Seed.graph,Matrix.one_apply,eq_comm]

lemma tide_rift [Fintype ι] :
    ∃ a > 0, ∀ ε > 0, ∃ c > 0, ∃ b > 0, ∀ p m n : ℕ, ∀ i w, 1 ≤ ‖w‖ → ‖w‖ ≤ exp b →
      ∃ B : Matrix (Raw ι m n) (Fin p) ℂ,
        MatSmall (-a*n + c*p) (s.tide P t p m (place (P i) w) - s.obst P m n * B) ∧
        MatSmall (ε*(n+m) + c*p) B ∧
        ∀ j k, dock j ≠ i → B j k = 0 := by
  obtain ⟨a,ha,h⟩ := H.other.rift ht.dual
  refine ⟨a,ha,fun ε hε => ?_⟩
  obtain ⟨c,hc,b,hb,g⟩ := h ε hε
  refine ⟨c,hc,b,hb,fun p m n i w hw hw' => ?_⟩
  obtain ⟨B,he,hB,hd⟩ := g p n m i w hw hw'
  refine ⟨_, ?_, (hB.transpose.submatrix (Equiv.sumComm _ _) Fin.rev).neg, ?_⟩
  · rw [Matrix.mul_neg,H.obst_graph,Matrix.submatrix_mul_equiv,
      ← Matrix.transpose_mul, Seed.tide, neg_sub_neg, ← neg_sub]
    exact (he.transpose.submatrix id Fin.rev).neg
  · intro j k hn
    rw [Matrix.neg_apply, Matrix.submatrix_apply, Matrix.transpose_apply, hd _ _ (by cases j <;> exact hn),
      neg_zero]

end Sound

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
