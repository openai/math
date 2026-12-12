module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Branch
import OAI.NumberTheory.Transcendence.Shared.HeightScale
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

/-!
# Packet height bound from affine coordinates

For the §5.5 and §10.1 applications in *Arithmetic estimates*; establishes
the premise from (M1)/(K1). As there, a single fixed generating tuple suffices.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open MarkedSystems OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Arith

variable {H : Hall} {I ι : Type} {u : Ultrafilter ι} {α : ℝ} {ν : Type}

/-- All coordinates of branch points are algebraic. -/
public lemma Branch.mem_closure (B : Branch H I) (x : H.A) :
    B.pt x ∈ algebraicClosure ℚ ℂ := by
  let z : B.leaf.D := ⟨_, B.mem x⟩
  exact mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic z).algHom B.leaf.D.val)

public lemma Branch.height_le_affineHeight [Finite ν] (B : Branch H I) (g : ν → H.A) (j : ν) :
    height (B.pt (g j)) ≤ affineHeight (fun i => B.pt (g i)) := by
  let y : ν → B.leaf.D := fun i => ⟨_, B.mem (g i)⟩
  change height (B.leaf.D.val (y j)) ≤ affineHeight (fun i => B.leaf.D.val (y i))
  rw [height_map, affineHeight_map]
  exact Arith.height_le_affineHeight (Set.finite_range _) _

private lemma all_coords (s : ExpScale ι) (b : ι → Branch H I) (g : ν → H.A)
    (hg : Algebra.adjoin H.E (Set.range g) = ⊤)
    (h : ∀ j, s.HeightO (fun n => (b n).pt (g j))) (x : H.A) :
    s.HeightO (fun n => (b n).pt x) := by
  have : Algebra.IsAlgebraic ℚ ↥(algebraicClosure ℚ ℂ) := algebraicClosure.isAlgebraic ..
  suffices s.OfLight (algebraicClosure ℚ ℂ) (fun n => (b n).pt x) from this.height
  have hx : x ∈ Algebra.adjoin H.E (Set.range g) := hg ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem _ hj =>
    rcases hj with ⟨j, rfl⟩
    exact ⟨fun _ => Branch.mem_closure _ _, h _⟩
  | algebraMap x =>
    refine ⟨fun _ => Branch.mem_closure _ _, ?_⟩
    simp only [Sol.commutes]
    exact s.heightO_const _
  | add _ _ _ _ ih jh =>
    simpa only [map_add] using ih.add jh
  | mul _ _ _ _ ih jh =>
    simpa only [map_mul] using ih.mul jh

/-- From the height condition in fixed affine coordinates, allowing
a constant factor by padding `α` in applications as in the text.
Here this lemma takes exact coefficient 1. -/
public theorem blade_of_m1 (k : LogScale u) (b : ι → Branch H I)
    (hr : Branch.Returns u b)
    [Finite ν] (g : ν → H.A) (hg : Algebra.adjoin H.E (Set.range g) = ⊤)
    (h : ∀ᶠ n in u, 1 + affineHeight (fun i => (b n).pt (g i)) +
      Real.log (k.height n) ≤ (b n).leaf.δ * (k.height n)^α) :
    BranchHeight k b α := by
  let B := fun n => (k.height n)^α * (b n).leaf.δ
  have hl : ∀ᶠ n in u, ‖Real.log (k.height n)‖ ≤ B n := by
    filter_upwards [h, k.grows.eventually (eventually_ge_atTop 1)] with n hn hk
    rw [Real.norm_of_nonneg (Real.log_nonneg hk)]
    rw [mul_comm] at hn
    exact le_trans (le_add_of_nonneg_left (add_nonneg zero_le_one (affineHeight_nonneg _))) hn
  let s : ExpScale ι := ⟨u, B, tendsto_atTop_mono' _
    (hl.mono fun n hn => le_trans (le_abs_self _) hn) k.log.grows⟩
  refine ⟨hr, .of_bound' (hl.mono fun _ hn => hn.trans (le_abs_self _)), fun x =>
    all_coords s b g hg (fun j => ?_) x⟩
  apply Asymptotics.IsBigO.of_bound'
  filter_upwards [h, k.grows.eventually (eventually_ge_atTop 1)] with n hn hk
  rw [mul_comm] at hn
  rw [Real.norm_of_nonneg (height_nonneg _)]
  exact ((b n).height_le_affineHeight g j).trans <|
    (le_add_of_nonneg_left zero_le_one).trans <|
    (le_add_of_nonneg_right (Real.log_nonneg hk)).trans <|
    hn.trans (le_abs_self _)

/-- Conversely, for any fixed tuple. -/
public theorem BranchHeight.affine {k : LogScale u} {b : ι → Branch H I}
    (h : BranchHeight k b α) [Finite ν] (g : ν → H.A) :
    (fun n => affineHeight (fun i => (b n).pt (g i))) =O[↑u]
      (fun n => (k.height n)^α * (b n).leaf.δ) := by
  let := Fintype.ofFinite ν
  let rows := fun (i : ν) n => height ((b n).pt (g i))
  have ht : (fun n => ∑ i, rows i n) =O[↑u] (fun n => (k.height n)^α * (b n).leaf.δ) :=
    .fun_sum fun i _ => h.cost (g i)
  refine Asymptotics.IsBigO.trans (.of_bound' (Eventually.of_forall fun n => ?_)) ht
  rw [Real.norm_of_nonneg (affineHeight_nonneg _)]
  refine le_trans ?_ (le_abs_self _)
  let y : ν → (b n).leaf.D := fun i => ⟨_, (b n).mem (g i)⟩
  let φ := (b n).leaf.D.val
  change affineHeight (fun i => φ (y i)) ≤ ∑ i, height (φ (y i))
  rw [affineHeight_map]
  simp only [height_map]
  exact affineHeight_le_sum _

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
