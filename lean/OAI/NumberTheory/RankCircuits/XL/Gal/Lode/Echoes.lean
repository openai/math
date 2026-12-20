module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Pith

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

open Topology

variable {p q : Nat.Primes}

variable (hq : q ≠ p) {r : LRes p q} (Y : Lifting r)

lemma cross (q : Nat.Primes) {w} (hw : w ∈ wild q) :
    tau q * w ∈ inertia q := (inertia q).mul_mem (tau_mem q) (wild_le_inertia q hw)

lemma profile {Z : Lifting r} (e : Y.profile = Z.profile) {i} (hi : i ∈ inertia q) :
    Y.tr i = Z.tr i := congrFun e ⟨i,hi⟩

lemma two (h : Y.profile = fun _ => 2) {i} (hi : i ∈ inertia q) : Y.tr i = 2 :=
  congrFun h ⟨i,hi⟩

lemma tr_one {i} (e : Y.rho i = 1) : Y.tr i = 2 := by rw [Lifting.tr, e, Two.tr_one]

lemma tr_tail (ht : Y.Tame) (g) {w} (hw : w ∈ wild q) : Y.tr (g*w) = Y.tr g := by
  rw [Lifting.tr, map_mul, ht w hw, mul_one, Lifting.tr]

lemma tau_trace : (Y.rho (tau q)^q.val).trace = Y.tr (tau q) := by
  rw [← map_pow]
  exact (congrArg Y.tr (show tau q ^ q.val = frob q * tau q * (frob q)⁻¹ by
    rw [frob_mul_tau, mul_inv_cancel_right])).trans (Y.tr_conj ..)

include hq

lemma recurs (w) (n : ℕ) :
    Y.tr (tau q^(n+2)*w) =
      Y.tr (tau q)*Y.tr (tau q^(n+1)*w) - Y.tr (tau q^n*w) := by
  simp only [Lifting.tr, map_mul, map_pow]
  rw [Nat.add_comm n 2, pow_add, mul_assoc, Two.tr_step (detY hq Y (tau_mem q)),
    ← mul_assoc, pow_succ']

lemma two_tests (Z : Lifting r) (h : ∀ w ∈ wild q,
    Y.tr w = Z.tr w ∧ Y.tr (tau q*w) = Z.tr (tau q*w)) : Y.profile = Z.profile := by
  funext i
  refine spread i.2 (isClosed_eq Y.continuous_tr Z.continuous_tr) fun n w hw => ?_
  induction n using Nat.twoStepInduction with
  | zero => rw [pow_zero, one_mul]; exact (h w hw).1
  | one => rw [pow_one]; exact (h w hw).2
  | more n b c =>
    have he : Y.tr (tau q) = Z.tr (tau q) := by simpa using (h 1 (wild q).one_mem).2
    rw [recurs hq, he, b, c, ← recurs hq]

lemma tame (ht : r.Tame) : Y.Tame :=
  fun w hw => (wild_iff hq Y hw).mpr (ht w hw)

lemma tame_match (Z : Lifting r) (ht : r.Tame) :
    Y.profile = Z.profile ↔ Y.tr (tau q) = Z.tr (tau q) := by
  refine ⟨fun e => profile Y e (tau_mem q), fun e => ?_⟩
  have hy := tame hq Y ht
  have hz := tame hq Z ht
  exact two_tests hq Y Z fun w hw => ⟨by rw [tr_one Y (hy w hw), tr_one Z (hz w hw)],
    by rw [tr_tail Y hy _ hw, tr_tail Z hz _ hw, e]⟩

lemma eigen :
    ∃ θ : QL p, θ ^ (q.val^2 - 1) = 1 ∧ Y.tr (tau q) = θ + θ⁻¹ ∧
      ∃ v, v ≠ 0 ∧ Y.rho (tau q) *ᵥ v = θ • v := by
  obtain ⟨u,e⟩ := Two.has_t (Y.tr (tau q))
  have d := detY hq Y (tau_mem q)
  refine ⟨u, ?_, e, Two.vec d e⟩
  rw [← Units.val_pow_eq_pow_val, Two.tame_period d e q.2.pos (tau_trace Y), Units.val_one]

lemma tau_power (d : ℕ) : Y.tr (tau q ^ (d * (q.val^2 - 1))) = 2 := by
  rw [Lifting.tr, map_pow]
  exact Two.trace_tame (detY hq Y (tau_mem q)) q.2.pos (tau_trace Y) d

lemma tame_two (ht : Y.Tame) (h : Y.tr (tau q) = 2) :
    Y.profile = (fun _ => 2) ∧ Y.HasInv := by
  have d := detY hq Y (tau_mem q)
  have e := h.trans Two.t_one.symm
  constructor
  · funext i
    refine spread i.2 (isClosed_eq Y.continuous_tr continuous_const) fun n w hw => ?_
    rw [tr_tail Y ht _ hw, Lifting.tr, map_pow, Two.trace_pow d e, one_pow, Two.t_one]
  obtain ⟨v,hv,he⟩ := Two.vec d e
  rw [Units.val_one, one_smul] at he
  refine ⟨v,hv,fun _ hi => spread hi
    (isClosed_eq (Y.continuous.matrix_mulVec continuous_const) continuous_const)
    fun n w hw => ?_⟩
  rw [map_mul, ht w hw, mul_one, map_pow]
  induction n with
  | zero => rw [pow_zero, Matrix.one_mulVec]
  | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, he]

lemma tame_of_two (h : Y.profile = fun _ => 2) : Y.Tame := by
  intro w hw
  have hi := wild_le_inertia q hw
  exact Two.finite_pos (detY hq Y hi) (wild_finite hq Y hw) (two Y h hi)

lemma two_inv (h : Y.profile = fun _ => 2) : Y.HasInv :=
  (tame_two hq Y (tame_of_two hq Y h) (two Y h (tau_mem q))).2

lemma interface (hu : r.Ur) (hy : Y.Solid) {s} (hs : Y.StSign s) :
    ∃ Z : Lifting r, Z.Solid ∧ Z.Ur ∧ Z.StSign s := by
  obtain ⟨f,c,e,hf,h⟩ := projection q
  let Z : Lifting r :=
    { rho := Y.rho.comp f
      continuous := Y.continuous.comp c
      det := fun g => by
        rw [MonoidHom.comp_apply, Y.det, ← (brings _ _ _).mpr (cyc hq (h g))]
      reduction := fun g => by
        rw [(brings _ _ _).mpr (hu _ (h g))]
        exact Y.reduction _ }
  have hz : Z.Ur := by
    intro i hi
    change Y.rho (f i) = 1
    rw [hf i hi, map_one]
  exact ⟨Z, fun g => hy (f g), hz, funext (fun i => tr_one Z (hz _ i.2)),
    (congrArg Y.tr e).trans hs.2⟩
