module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.PatrolStation
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneAct
public import OAI.NumberTheory.Langlands.LatticeModifications.TagsResidue

/-!
# Bounded pieces for trials

Both the station interpretation (general labels) and, for archimedean
labels, the atlas of trial lists on actual plaques concern bounded pieces.
Here we see the bounded pieces for strings include all regions with bounded
endpoint lattice after reduction.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Set Wall _root_.OAI.NumberTheory.Langlands.Witt

section
variable {G : Ground} (F : FieldOver G)
  (x : Coset G.n G.E F.W F.Frame)

private lemma drift (j : G.J) {a b}
    (h₁ : (F.gauge j • x).Bounded a) (h₂ : x.Bounded b) :
    (J.gauge j).Bounded (a+b) := by
  let f := (unitBall.residue F.K).comp (algebraMap G.k _)
  have e : Gauge.map (Frame.red G.p F.K) (F.gauge j) =
      Gauge.map (Laurent.map f) (J.gauge j) := by
    rw [Laurent.map_comp,Gauge.map_comp_apply]
    ext
    exact Frame.red_of _
  cases x
  rw [Coset.smul_mk, Coset.bounded_mk,map_mul,e] at h₁
  rw [Coset.bounded_mk] at h₂
  obtain ⟨u,v⟩ : (Gauge.map (Laurent.map f) (J.gauge j)).Bounded (a+b) := by
    simpa using h₁.mul h₂.inv
  rw [← map_inv] at v
  exact ⟨fun e i k => (Laurent.fil_map_iff f.injective).mp (u e i k),
    fun e i k => (Laurent.fil_map_iff f.injective).mp (v e i k)⟩

end

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  (C : Scene S F)

@[expose]
public def lot (a : R.I → ℤ) : Set C.Strings :=
  { x | ∀ i, (x i).Bounded (a i) }

public lemma lot_bounded
    (hc : ∀ m : ℤ, IsCompact {j : R.J | (J.gauge j).Bounded m})
    (a) : BoundedPiece R.JAll (lot C a) := by
  intro x
  choose b hb using fun i => (x i).exists_bounded
  refine ⟨_,isCompact_pi_infinite (fun i => hc (a i + b i)), ?_⟩
  exact fun _ h i => drift F _ _ (h i) (hb i)

/-- Thus if we record from a trial list just its centers on the bounded piece,
that's enough even to see every trial whose ball meets the piece. -/
public lemma lot_ball (a) {s : ℝ} (hs : 0 < s) {x y} (hy : y ∈ C.ball x s) :
    x ∈ lot C a ↔ y ∈ lot C a :=
  forall_congr' fun i => (hy i).bounded_iff (Shape.Depths.Native.const (S := S) hs i)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
