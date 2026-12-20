module

public import OAI.NumberTheory.ShaFiniteness.Edge.Round
public import OAI.NumberTheory.ShaFiniteness.Tensor.Interface
public import OAI.NumberTheory.ShaFiniteness.Tensor.BlockIndep
public import OAI.NumberTheory.ShaFiniteness.Flags.Chamber
public import OAI.NumberTheory.ShaFiniteness.Ops.Cash

/-!
# Stars over a tensor model

In the edge proof we will use a family of stars, one per cell, whose points
are indexed by the small alphabet `Γ`. Pricing then gives a much bigger star.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory ProbabilityTheory Ops

variable [FlagTheory.{1}] {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} {T : TensorModel s} {p : Param} {ι : Type}

/-- Price a ray family, picking a cellwise endpoint according to each codeword. -/
def star (T : TensorModel s) (code : V → ι → p.Γ) (x : V → Option p.Γ → s.X)
    (l : Option ι) : s.X :=
  T.phi (fun v => x v (l.map (code v)))

/-- Single-register input to thermal packing; rays are already normalized.
`none` means the root. -/
structure Stars (T : TensorModel s) (p : Param) (ι : Type) where
  code : V → ι → p.Γ
  x : V → Option p.Γ → s.X
  center (v c) : len (x v c) = 0
  gaussian (v c) : ∃ V : NNReal, (V:ℝ) ≤ p.P ∧ displ 0 (x v c) = gaussianReal 0 V
  diff (v c) : displ (x v none) (x v (some c)) = gaussianReal 0 1
  radius (i) : 1 - 1/p.P^2000 ≤ dist (star T code x none) (star T code x (some i))
  bits : ℕ → Set ℕ
  disj : Pairwise (fun i j => Disjoint (bits i) (bits j))
  copy : ℕ → Gate
  ch (j v c) : s.meter.Ch (bits j) (s.meter.act (copy j) (x v c))

lemma cashLaw (T : TensorModel s) : CashLaw w Set.univ T.phi where
  pos := s.w_pos
  sum_one := s.w_sum
  sup_mem _ _ _ _ := trivial
  shift_mem _ _ _ := trivial
  mono _ _ _ _ := fun h => T.law.mono h
  cash {_} _ := T.law.cash _
  trace {_} _ := T.law.trace _

namespace Bnd
variable {r d d' : ℝ}

/-- The price preserves exponential bounds (via call prices). -/
lemma phi (T : TensorModel s) (hr : 0 < r)
    {x y : V → s.X} (h : ∀ v, Bnd (x v) (y v) r d) :
    Bnd (T.phi x) (T.phi y) r d := by
  have k := Bill.sum fun v => (h v).bill.scale (s.w_pos v).le
  rw [← Finset.sum_mul, s.w_sum, one_mul] at k
  refine (bill_iff hr).mpr (k.mono (tent_meas ..) (tent_nonneg _ _ _ _) fun u => ?_)
  have g := (cashLaw T).call_le (x := x) (y := y) (fun _ => trivial) (fun _ => trivial)
    (fun _ => r*u+d)
  rw [← Finset.sum_mul, s.w_sum, one_mul] at g
  refine (mul_le_mul_of_nonneg_left g (Real.exp_pos _).le).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

variable {x y x' y' : s.X}

/-- Product rule for exponential bounds. -/
lemma add {A D : Set ℕ} (h : Bnd x y r d) (k : Bnd x' y' r d') (hd : Disjoint A D)
    (hx : T.block.On A x) (hy : T.block.On A y)
    (hx' : T.block.On D x') (hy' : T.block.On D y') :
    Bnd (cadd x x') (cadd y y') r (d+d') := by
  refine ⟨h.pos, ?_⟩
  rw [T.block.displ_add hd hx hx' hy hy', add_div]
  exact h.moment.conv k.moment

lemma act (h : Bnd x y r d) (g : Gate) : Bnd (s.meter.act g x) (s.meter.act g y) r d :=
  ⟨h.pos, by rw [displ_gateAct]; exact h.moment⟩

end Bnd

namespace Stars
variable (D : Stars T p ι)

abbrev ray := star T D.code D.x

lemma regular (l) : Regular p (D.ray l) where
  norm := s.normalized
  center := by simp [ray, star, T.law.trace, D.center]
  upper := by
    rw [← T.law.zero]
    refine Bnd.phi T one_pos fun v => ?_
    obtain ⟨V, hv, hg⟩ := D.gaussian v (l.map (D.code v))
    exact (Bnd.gaussian one_pos hg).weaken (by linarith [p.P_pos])
  lower := by
    rw [← T.law.zero]
    refine Bnd.phi T one_pos fun v => ?_
    obtain ⟨V, hv, hg⟩ := D.gaussian v (l.map (D.code v))
    have hg' : displ (D.x v (l.map (D.code v))) 0 = gaussianReal 0 V := by
      rw [← displ_rev, hg, gaussianReal_map_neg, neg_zero]
    exact (Bnd.gaussian one_pos hg').weaken (by linarith [p.P_pos])

/-- Rounded rays for thermal packing. -/
def probe (l) := mesh p (D.ray l)

lemma dist_probe (l) : dist (D.ray l) (D.probe l) ≤ δ p :=
  (D.regular l).dist_mesh

lemma cap (l) : InCap (-(p.P^2)) (p.P^2) (D.probe l) :=
  mesh_cap p s.normalized _

lemma ray_on (j l) : T.block.On (D.bits j) (s.meter.act (D.copy j) (D.ray l)) := by
  rw [ray, star, ← T.law.act]
  exact T.phi_on (fun v => D.ch j v _)

lemma probe_on (j l) : T.block.On (D.bits j) (s.meter.act (D.copy j) (D.probe l)) := by
  intro t
  rw [cut_gateAct]
  let A := T.block.lattice (D.bits j)
  let e := s.meter.action (D.copy j)
  refine mesh_cut p (D.ray l) (fun U => e U ∈ A) ?_ ?_ ?_ t
  · rw [e.toPush.top]
    exact A.top_mem
  · rw [e.toPush.bot]
    exact A.bot_mem
  · intro s
    have h := D.ray_on j l s
    rw [cut_gateAct] at h
    exact h

lemma probe_act_cap (j l) : Capped (s.meter.act (D.copy j) (D.probe l)) := by
  apply Simple.capped
  refine ((mesh_simple p (D.ray l)).finite.image (s.meter.action (D.copy j))).subset ?_
  rintro _ ⟨t, rfl⟩
  rw [cut_gateAct]
  exact ⟨_,⟨_,rfl⟩,rfl⟩

lemma probe_radius (i) :
    1 - 1/p.P^1000 ≤ dist (D.probe none) (D.probe (some i)) ^ 2 := by
  have h := (D.radius i).trans ((dist_triangle4 (D.ray none) (D.probe none)
    (D.probe (some i)) (D.ray (some i))).trans (add_le_add
      (add_le_add (D.dist_probe none) le_rfl) ((dist_comm ..).trans_le (D.dist_probe _))))
  have : 2 * (1/p.P^2000 + 2 * δ p) ≤ 1/p.P^1000 := by money
  linarith [sq_nonneg (dist (D.probe none) (D.probe (some i)) - 1)]

end Stars
end OAI.NumberTheory.ShaFiniteness.Edge
