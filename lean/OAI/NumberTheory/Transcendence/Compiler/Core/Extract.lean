module

public import OAI.NumberTheory.Transcendence.Compiler.Core.Encode
import OAI.NumberTheory.Transcendence.MatrixApprox.Tensor

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open Classical
open Tensor.Sensor MatrixApprox MvPolynomial
open MumfordTate.L (layout)
open Real (exp)

variable {S Y M Y' M' : Type}
variable [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
variable {A : Matrix (S × Y' × M') (S × Y × M) ℂ}

theorem Plays.contract {i j : S} {x y}
    (h : Plays A i x j y)
    {U : Type} (R : Matrix ((S × Y) × M) U ℂ) (u : U) :
    ∑ v : Y' × M', x v * (layout A * R) ((i,v.1),v.2) u =
      ∑ b, ∑ m, y (b,m) * R ((j,b),m) u := by
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [layout, Matrix.submatrix_apply, Equiv.prodAssoc_apply, Prod.mk.eta,
    ← mul_assoc, ← Finset.sum_mul, h.coeff, ite_mul, zero_mul, ← Finset.ite_sum_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

namespace Setup.Demonstration

variable {s : Setup} {q : ℝ} (d : s.Demonstration A q)

theorem recovers (i : s.I) (w : s.XGrid) :
    Samples.Recovers s.degree q (d.sample i) (s.node w) := by
  simpa [Samples.Recovers] using d.solves i 0 le_rfl (s.node w)
    (fun b => (s.node_norm w b).trans (Real.exp_zero.symm.le))

def weight (i : s.I) (w : s.XGrid) : d.J → ℂ := (d.recovers i w).choose

def sector (i : s.I) (j : d.J) := d.pick (i,j)

theorem sector_inj (i : s.I) : Function.Injective (d.sector i) :=
  fun _ _ e => (Prod.mk.inj (d.inj e)).2

-- Explicit d binder, because predicate/term returns fixed type.
def extraction (d : s.Demonstration A q) :
    Restr ⟨S × Y, M, S × Y', M'⟩ s.raw.ports ℂ where
  a := Matrix.of fun ky iwh =>
    Function.extend d.pick
      (fun ij =>
        if ij.1 = iwh.1 then
          eval (d.sample ij.1 ij.2) (s.pin iwh.2.1) *
          d.states.encode (s.pin iwh.2.2) ky.2
        else 0)
      (fun _ => 0) ky.1
  w := Matrix.of fun m xy => d.memory.encode (s.ask xy.1 xy.2) m
  c := Matrix.of fun iwt ky =>
    Function.extend (d.sector iwt.1)
      (fun j => d.weight iwt.1 iwt.2.1 j * powMon (d.y' ky.2) (s.node iwt.2.2))
      (fun _ => 0) ky.1
  b := Matrix.of fun zv m =>
    powMon (d.m' m) (Sum.elim (s.zNode zv.1) (s.node zv.2))

/-! ## Decoding reduces to selected sectors -/

theorem decode (i : s.I) (w : s.XGrid) (t : s.YGrid) (z : s.ZGrid) (v : s.YGrid)
    {U : Type} (T : Matrix ((S × Y') × M') U ℂ) (u : U) :
    (d.extraction.c.kronecker d.extraction.b * T) ((i,w,t), z,v) u =
      ∑ j, d.weight i w j *
        ∑ m : Y' × M',
          ev₂ d.y' d.m' (s.node t) (Sum.elim (s.zNode z) (s.node v)) m *
          T ((d.sector i j,m.1),m.2) u := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [extraction, Matrix.kroneckerMap_apply, Matrix.kronecker, Matrix.of_apply]
  symm
  refine Fintype.sum_of_injective (d.sector i) (d.sector_inj i) _ _ ?_ ?_
  · intro k hk
    simp [Function.extend_apply' _ _ _ (show ¬∃ j, d.sector i j = k from hk)]
  · intro j
    simp only [(d.sector_inj i).extend_apply, Fintype.sum_prod_type, Finset.mul_sum,
      ev₂, mul_assoc]

/-! ## Reading at one sample -/

theorem play (i : s.I) (j : d.J) (r : s.H → ℂ) (p : s.B → ℂ) (l : s.H → ℂ)
    (k : s.I) (w : s.XGrid) (h : s.YGrid) (x : s.XGrid) (y : s.YGrid) :
    ∑ m : Y' × M',
      ev₂ d.y' d.m' r (Sum.elim p l) m *
      (layout A * d.extraction.a.kronecker d.extraction.w)
        ((d.sector i j,m.1),m.2) ((k,w,h), x,y) =
    if i = k then
      (eval (d.sample i j) (s.pin w) *
        eval (Sum.elim (p - d.sample i j) r) (s.ask x y)) *
      eval l (s.pin h)
    else 0 := by
  rw [sector, (d.action i j r p l).contract]
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, extraction, Matrix.of_apply,
    d.inj.extend_apply, ev₂]
  by_cases e : i = k
  · simp only [ite_eq_left e]
    rw [← d.memory.decode (s.ask_ok x y), ← d.states.decode (s.pin_ok h)]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  · simp [e]

/-! ## Interpolate -/

theorem at_node (i k : s.I) (w u : s.XGrid) (t : s.YGrid) (z : s.ZGrid)
    (v h : s.YGrid) (x : s.XGrid) (y : s.YGrid) :
    d.extraction.act (layout A) ((i,w,t), z,v) ((k,u,h), x,y) =
    if i = k then
      (eval (s.node w) (s.pin u) *
        eval (Sum.elim (s.zNode z - s.node w) (s.node t)) (s.ask x y)) *
      eval (s.node v) (s.pin h)
    else 0 := by
  rw [Restr.act, Matrix.mul_assoc, d.decode]
  simp_rw [d.play]
  by_cases e : i = k
  · obtain ⟨p,hp,h⟩ := s.response u x y z t
    simp only [ite_eq_left e, ← h]
    rw [(d.recovers i w).choose_spec.2 p hp, Finset.sum_mul]
    simp only [weight, mul_assoc]
  · simp [e]

theorem extraction_eq : d.extraction.act (layout A) = s.raw.ideal ℂ := by
  apply Matrix.ext
  rintro ⟨⟨i,w,t⟩, z,v⟩ ⟨⟨k,u,h⟩, x,y⟩
  rw [d.at_node, s.pin_eval, s.ask_eval, s.pin_eval]
  simp only [Target.ideal, raw, Target.ports, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  simp only [← ite_and]
  split_ifs with left right right <;> try rfl
  · obtain ⟨rfl,rfl,⟨rfl,rfl⟩,rfl⟩ := left
    exact (right rfl).elim
  · cases right
    exact (left ⟨rfl,rfl,⟨rfl,rfl⟩,rfl⟩).elim

/-! ## Bounds on the restriction -/

theorem weight_cost (i : s.I) (w : s.XGrid) (j : d.J) :
    ‖d.weight i w j‖ ≤ exp q :=
  (Finset.single_le_sum (f := fun k => ‖d.weight i w k‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (d.recovers i w).choose_spec.1

theorem c_cost : MatSmall q d.extraction.c := by
  rintro ⟨i,w,t⟩ ⟨k,m⟩
  rw [extraction]
  simp only [Matrix.of_apply]
  refine norm_extend _ _ (fun j => ?_) k
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (norm_powMon_le_one _ (s.node_norm t))).trans (d.weight_cost i w j)

theorem b_cost : MatSmall 0 d.extraction.b := by
  rintro ⟨z,v⟩ m
  rw [Real.exp_zero]
  change ‖powMon _ (Sum.elim (s.zNode z) (s.node v))‖ ≤ 1
  apply norm_powMon_le_one
  rintro (i|i)
  · exact s.zNode_norm z i
  · exact s.node_norm v i

theorem a_cost (v : s.Valid) : MatSmall (s.fee q + s.fee q) d.extraction.a := by
  rintro ⟨k,m⟩ ⟨i,w,h⟩
  rw [extraction]
  simp only [Matrix.of_apply]
  refine norm_extend _ _ (fun ij => ?_) k
  split
  · exact norm_mul_le_exp
      (v.base_cost d.sufficient w (d.size _ _))
      (d.states.norm_encode (v.pin_cost d.sufficient h) m)
  · rw [norm_zero]
    exact (Real.exp_pos _).le

theorem w_cost (v : s.Valid) : MatSmall (s.fee q) d.extraction.w := by
  rintro m ⟨x,y⟩
  exact d.memory.norm_encode (v.ask_cost d.sufficient x y) m

open Fintype (card)

private theorem log_format (hq : 0 ≤ q)
    (hs : (card S : ℝ) ≤ exp q) (hy : (card Y : ℝ) ≤ exp q) (hm : (card M : ℝ) ≤ exp q) :
    Real.log (card ((S × Y) × M)) ≤ q + q + q := by
  rcases (Nat.cast_nonneg (α := ℝ) (card ((S × Y) × M))).eq_or_lt with e|p
  · rw [← e, Real.log_zero]
    positivity
  rw [Real.log_le_iff_le_exp p, Real.exp_add, Real.exp_add,
    Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
  gcongr

theorem stable (v : s.Valid)
    {T : Matrix ((S × Y') × M') ((S × Y) × M) ℂ}
    (he : MatSmall (-s.threshold q) (layout A - T)) :
    MatSmall (-(s.R^100 * s.L)) (d.extraction.act T - s.raw.ideal ℂ) := by
  rw [← d.extraction_eq, Restr.act, Restr.act, ← Matrix.sub_mul, ← Matrix.mul_sub,
    ← neg_sub (layout A) T]
  apply (((d.c_cost.kronecker d.b_cost).mul he.neg).mul
    ((d.a_cost v).kronecker (d.w_cost v))).mono
  have Li := log_format d.sufficient d.sectors d.stateIn d.memIn
  have Lo := log_format d.sufficient d.sectors d.stateOut d.memOut
  linarith [d.sufficient, v.fee_ge d.sufficient, v.threshold_fee d.sufficient]

include d in
theorem good (v : s.Valid) (G : Defender s.sensor)
    {N : Matrix ((S × Y') × M') ((S × Y) × M) ℂ} {r : ℝ}
    (hn : Near r (-s.threshold q) N (layout A)) :
    ¬ (s.inducedGame G).lost 0 r N := by
  intro h
  obtain ⟨T,hT,he⟩ := h.near hn.symm (show 0 + r ≤ r by simp)
  apply Idle.good s.Extra (s := s.raw) G (M := d.extraction.act T)
  · exact (s.inducedGame G).restrict d.extraction hT
  · exact d.stable v he

end Setup.Demonstration

end OAI.NumberTheory.Transcendence.Compiler
