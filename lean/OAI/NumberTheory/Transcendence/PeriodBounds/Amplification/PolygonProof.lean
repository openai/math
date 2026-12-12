module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.Polygon
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.BoundaryEstimates
import all OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CircleInterpolation

-- Reuse hidden chord polygon interpolation.

/-!
# Proof: geodesic polygons

Uses and adapts ThetaGates (piecewise geodesic interpolation in `Buoy`).
We combine the meshes here (see tile and GridMesh namespaces).
This adapts the proofs of `VisorProof` and `PlinthProof`.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Supply
open OAI.NumberTheory.Transcendence.Schanuel CAT ThetaGates Filter Topology
open scoped unitInterval

universe i u v
variable {X : Type u} [MetricSpace X] [Space X] {n : ℕ}

private lemma coverage (hn : 0 < n) (z : Circle) :
    ∃ j : Fin n, ∃ t, tile j t = z := by
  obtain ⟨r,rfl⟩ := turn_surj z
  obtain ⟨s,⟨hs,hs'⟩,e⟩ := turn_periodic.exists_mem_Ico₀ zero_lt_one r
  have np : (0:ℝ) < n := by positivity
  have lo := Nat.floor_le (mul_nonneg hs np.le)
  have hi := Nat.lt_floor_add_one (s * n)
  have ok : ⌊s*n⌋₊ < n := by exact_mod_cast lo.trans_lt (mul_lt_of_lt_one_left np hs')
  refine ⟨⟨_,ok⟩, ⟨s*n - ⌊s*n⌋₊, by constructor <;> linarith⟩, ?_⟩
  change turn ((⌊s*n⌋₊ + (s*n - ⌊s*n⌋₊))/n) = _
  rw [add_sub_cancel, mul_div_cancel_right₀ _ np.ne']
  exact e.symm

public lemma tile_eq (j : Fin n) (t : I) :
    tile j t = turn ((((j.val : ℤ) : ℝ) + t) / n) := by rw [Int.cast_natCast]; rfl

namespace tile

public lemma spans (hn : 0 < n) (z : Circle) :
    ∃ j : ℤ, ∃ t : I, z = turn ((j + t) / n) :=
  let ⟨k,t,e⟩ := coverage hn z
  ⟨k.val, t, e.symm.trans (tile_eq k t)⟩

public lemma periodic_vertices (hn : 0 < n) :
    Function.Periodic (fun j : ℤ => turn (j/n)) n := by
  intro j
  dsimp only
  rw [Int.cast_add, Int.cast_natCast, add_div,
    div_self (by positivity : (n:ℝ) ≠ 0), turn_periodic]

public lemma spline (hn : 0 < n) (p : ℤ → X) (hp : Function.Periodic p n) :
    ∃ g : C(Circle,X), ∀ (j : ℤ) (t : I),
      g (turn ((j+t)/n)) = chord (p j) (p (j+1)) t := by
  obtain ⟨g,h⟩ := ThetaGates.line_arc n p hp
  refine ⟨g,fun j t => ?_⟩
  rw [h, div_mul_cancel₀ _ (by positivity), ThetaGates.line_grid _ j
      ⟨le_add_of_nonneg_right t.prop.1, add_le_add_right t.prop.2 _⟩,
    add_sub_cancel_left]
  simp

end tile

public abbrev GridMesh (n : ℕ) (p : Circle → X) (g : C(Circle,X)) : Prop :=
  ∀ (i : ℤ) (t : I),
    g (turn ((i+t)/n)) = chord (p (turn (i/n))) (p (turn ((i+1)/n))) t

public lemma tile.exists_mesh (hn : 0 < n) (p : Circle → X) : ∃ g, GridMesh n p g := by
  obtain ⟨g,h⟩ := tile.spline hn (fun i => p (turn (i/n)))
    (fun i => congrArg p (tile.periodic_vertices hn i))
  exact ⟨g,fun i t => by rw [h]; simp⟩

public lemma GridMesh.atTile {p : Circle → X} {g : C(Circle,X)}
    (h : GridMesh n p g) (j : Fin n) (t : I) :
    g (tile j t) = chord (p (tile j 0)) (p (tile j 1)) t := by
  rw [tile_eq,tile_eq,tile_eq,h]; simp

private lemma GridMesh.poly {p : Circle → X} {g : C(Circle,X)}
    (h : GridMesh n p g) (hn : 0 < n) : polygon n g :=
  ⟨hn, fun j t => by rw [h.atTile j t, h.atTile j 0, h.atTile j 1, chord_zero, chord_one]⟩

public lemma tile.approx (f : C(Circle,X)) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ g, GridMesh n f g → ∀ z, dist (f z) (g z) < ε := by
  obtain ⟨δ,d,uc⟩ := Metric.uniformContinuous_iff.mp
    ((CompactSpace.uniformContinuous_of_continuous f.continuous).comp uniform_turn)
    (ε/2) (half_pos e)
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds d)] with n pos thin
  change 1 / (n:ℝ) < δ at thin
  intro g hg z
  obtain ⟨j,t,rfl⟩ := coverage pos z
  have near (s : I) : dist (f (tile j s)) (f (tile j t)) ≤ ε / 2 := by
    refine (uc (a := ((j.val : ℝ)+s) / n) (b := ((j.val : ℝ)+t) / n)
      (lt_of_le_of_lt ?_ thin)).le
    rw [Real.dist_eq, ← sub_div, add_sub_add_left_eq_sub, abs_div,
      abs_of_pos (by positivity : (0:ℝ) < n)]
    gcongr
    rw [abs_le]
    constructor
    · linarith only [s.prop.left,t.prop.right]
    · linarith only [t.prop.left,s.prop.right]
  rw [dist_comm, hg.atTile]
  refine lt_of_le_of_lt ?_ (half_lt_self e)
  exact Geoconvex.closedBall _ _ (near 0) (near 1) t

private lemma localApprox (f : C(Circle,X))
    {ε : ℝ} (e : 0 < ε) :
    ∃ n g, polygon n g ∧ ∀ z : Circle, dist (f z) (g z) < ε := by
  obtain ⟨n,pos,d⟩ := ((eventually_gt_atTop (0:ℕ)).and (tile.approx f e)).exists
  obtain ⟨g,h⟩ := tile.exists_mesh pos f
  exact ⟨n,g,h.poly pos,d g h⟩

variable {ι : Type i}

public lemma polyThrough {Y : ι → Type u} [∀ i, MetricSpace (Y i)] [∀ i, Space (Y i)]
    {U : Ultrafilter ι} {o : ∀ i, Y i}
    {f : C(Circle, UL U o)} {g : ∀ i, C(Circle, Y i)} (hn : 0 < n)
    (h : ∀ k : Fin n,
      ∃ a b : ∀ i, Y i, ∃ A B : UL U o, UL.Lim a A ∧ UL.Lim b B ∧
        (∀ s, f (tile k s) = chord A B s) ∧
        (∀ i s, g i (tile k s) = chord (a i) (b i) s)) :
    UL.LimC (fun i => g i) f := by
  intro z w hz
  choose j t e using (fun i => coverage hn (z i))
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨k,hk⟩ : ∃ k, Tendsto j U (𝓝 k) := ⟨_,(U.map j).le_nhds_lim⟩
  obtain ⟨s,hs⟩ : ∃ s, Tendsto t U (𝓝 s) := ⟨_,(U.map t).le_nhds_lim⟩
  have fixed : ∀ᶠ i in (U : Filter ι), k = j i :=
    hk.eventually (eventually_nhds_iff.mpr ⟨{k},fun _ h => Eq.symm h,
      isOpen_discrete _, rfl⟩)
  have ck : Continuous (tile k) := by unfold tile; fun_prop
  have eq : w = tile k s :=
    tendsto_nhds_unique_of_eventuallyEq hz ((ck.tendsto s).comp hs)
      (fixed.mono fun i hi => by rw [hi]; exact (e i).symm)
  obtain ⟨_,_,_,_,a,b,p,q⟩ := h k
  rw [eq, p]
  refine (a.chord b hs).congr ?_
  filter_upwards [fixed] with i hi
  rw [← e, ← hi, q]

private lemma lace {Y : ι → Type u} [∀ i, MetricSpace (Y i)] [∀ i, Space (Y i)]
    (U : Ultrafilter ι) (o : ∀ i, Y i)
    {n : ℕ} {f : C(Circle, UL U o)} (h : polygon n f)
    (p : tile.joints n → ∀ j, Y j) (hp : ∀ z, UL.Lim (p z) (f z)) :
    ∃ g : ∀ j, C(Circle, Y j), (∀ j, polygon n (g j)) ∧
      (∀ j, ∀ z : tile.joints n, g j z = p z j) ∧ UL.LimC (fun j => g j) f := by
  classical
  let v (z : Circle) := if hz : z ∈ tile.joints n then p ⟨z,hz⟩ else o
  choose g a using fun i => tile.exists_mesh h.1 (fun z => v z i)
  refine ⟨g,fun i => (a i).poly h.1, ?_, polyThrough h.1 ?_⟩
  · rintro i ⟨z,hz⟩
    change g i z = _
    rw [← show v z = p ⟨z,hz⟩ from dite_eq_left hz]
    rcases hz with ⟨j,rfl|rfl⟩
    · rw [(a i).atTile, chord_zero]
    · rw [(a i).atTile, chord_one]
  · intro k
    have m (z) (hz : z ∈ tile.joints n) : UL.Lim (v z) (f z) := by
      rw [show v z = p ⟨z,hz⟩ from dite_eq_left hz]
      exact hp ⟨z,hz⟩
    exact ⟨_,_,_,_, m _ ⟨k,.inl rfl⟩, m _ ⟨k,.inr rfl⟩, h.2 k, fun i => (a i).atTile k⟩

public theorem polygons : Polygons.{i,u,v} where
  cover := coverage
  localApprox := localApprox
  stage P f _ e := by
    obtain ⟨j,u,d⟩ := (P.maps Circle).approx f (half_pos e)
    obtain ⟨n,g,h,hg⟩ := localApprox u (half_pos e)
    refine ⟨n,j,g,h,fun z => (dist_triangle _ (P j (u z)) _).trans_lt ?_⟩
    rw [(P.iso j).dist_eq]
    exact (add_lt_add ((ContinuousMap.dist_apply_le_dist z).trans_lt d) (hg z)).trans_eq
      (add_halves _)
  lift U o _ f h := by
    obtain ⟨g,q,-,r⟩ := lace U o h (fun z => (f z).rep) (fun _ => UL.lim_rep _)
    exact ⟨g, q, r⟩
  lace := lace

end OAI.NumberTheory.Transcendence.PeriodBounds.Supply
