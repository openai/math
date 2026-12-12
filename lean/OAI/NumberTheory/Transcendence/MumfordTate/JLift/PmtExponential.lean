module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PmtGraded
public import Mathlib.RingTheory.Nilpotent.Exp
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PMTSpec

/-!
# Exponential normal forms

Semistable target systems: a graded unramified system twisted by exponentiating
monodromy in degree h, against the Kummer class. Here we define them, show they
are systems, and show strong solvability.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.Pmt

open Arith.Local Deep

variable {p : ℕ} [Fact p.Prime]

section

variable {A S : Type*} [Ring A] [Algebra ℚ_[p] A] [Ring S] [Algebra ℚ_[p] S]

variable (p)

/-- Use the usual nilpotent exponential, through the given ℚp-algebra. -/
def ex (x : A) : A :=
  letI := Module.compHom A (algebraMap ℚ ℚ_[p])
  IsNilpotent.exp x

lemma ex_add {x y : A} (hc : Commute x y) (hx : IsNilpotent x) (hy : IsNilpotent y) :
    ex p (x+y) = ex p x * ex p y :=
  letI := Module.compHom A (algebraMap ℚ ℚ_[p])
  IsNilpotent.exp_add_of_commute hc hx hy

lemma ex_sum {x : A} {m : ℕ} (h : x^m=0) :
    ex p x = ∑ i ∈ Finset.range m, algebraMap ℚ ℚ_[p] ((i.factorial : ℚ)⁻¹) • (x^i) :=
  letI := Module.compHom A (algebraMap ℚ ℚ_[p])
  IsNilpotent.exp_eq_sum h

lemma commute_ex {x y : A} (hc : Commute y x) (hx : IsNilpotent x) :
    Commute y (ex p x) := by
  obtain ⟨_,hm⟩ := hx
  rw [ex_sum p hm]
  exact Commute.sum_right _ _ _ fun i _ => (hc.pow_right i).smul_right _

lemma ex_map (f : A →+* S) {x : A} (hx : IsNilpotent x) : f (ex p x) = ex p (f x) :=
  letI := Module.compHom A (algebraMap ℚ ℚ_[p])
  letI := Module.compHom S (algebraMap ℚ ℚ_[p])
  hx.map_exp f

lemma ex_mem (B : Subalgebra ℚ_[p] A) {x} (h : x ∈ B) (hx : IsNilpotent x) :
    ex p x ∈ B := by
  obtain ⟨_,hm⟩ := hx
  rw [ex_sum p hm]
  exact B.sum_mem (fun i _ => B.smul_mem (B.pow_mem h i) _)

lemma continuous_ex {X : Type*} [TopologicalSpace X]
    [TopologicalSpace A] [IsTopologicalRing A] [ContinuousSMul ℚ_[p] A]
    {f : X → A} {m : ℕ} (hf : Continuous f) (h : ∀ x, f x ^ m = 0) :
    Continuous (fun x => ex p (f x)) := by
  simp_rw [ex_sum p (h _)]
  exact continuous_finsetSum _ (fun i _ => continuous_const.smul (hf.pow i))

end

variable {n : Type} [Fintype n] [DecidableEq n]

section

variable (p) {R S : Type} [CommRing R] [Algebra ℚ_[p] R] [CommRing S] [Algebra ℚ_[p] S]
  {w : n → ℤ} {X : Matrix n n R}

lemma ex_map_matrix {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) (h : IsNilpotent X) : (ex p X).map f = ex p (X.map f) :=
  ex_map p (RingHomClass.toRingHom f).mapMatrix h

lemma ex_tail {d} (hd : 1 ≤ d) (hx : ShiftGE w w d X) :
    ShiftGE w w (d+1) (ex p X - 1 - X) := by
  obtain ⟨m,hm⟩ := (hx.down hd).isNilpotent
  have hm' : X^(m+1+1) = 0 := by rw [pow_succ, pow_succ, hm, zero_mul, zero_mul]
  rw [ex_sum p hm', Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, pow_zero,
    one_smul, add_sub_cancel_right, Nat.reduceAdd, Nat.factorial_one, pow_one]
  refine Finset.sum_induction _ _ (fun _ _ => ShiftGE.add) .zero (fun i _ => ?_)
  exact ((hx.pow (i+1+1)).down (by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul]
    have := mul_nonneg (Int.natCast_nonneg i) (show 0 ≤ d by omega)
    omega)).smul _

lemma ex_diff {d} (hd : 1 ≤ d) (hx : ShiftGE w w d X) : ShiftGE w w d (ex p X - 1) := by
  rw [← sub_add_cancel (ex p X - 1) X]
  exact ((ex_tail p hd hx).down (by omega)).add hx

lemma ex_tri (hx : ShiftGE w w 1 X) : ShiftGE w w 0 (ex p X) := by
  rw [← sub_add_cancel (ex p X) 1]
  exact ((ex_diff p le_rfl hx).down (by decide)).add .one

lemma ex_gr (hx : ShiftGE w w 1 X) : shiftPart w w 0 (ex p X) = 1 := by
  have := (ex_diff p le_rfl hx).part_zero (show (0 : ℤ) < 1 from zero_lt_one)
  rwa [shiftPart_sub, shiftPart_zero_one, sub_eq_zero] at this

lemma ex_good (B : Subalgebra ℚ_[p] R) (hx : ShiftGE w w 1 X) (hm : X ∈ B.matrix) :
    Good B (ex p X) :=
  Good.unipotent (ex_mem p B.matrix hm hx.isNilpotent) (ex_tri p hx) (ex_gr p hx)

end

variable (p) in
structure LogData where
  κ : GQp p → ℤ_[p]
  ℓ : BD p
  cont : Continuous κ
  mem : ℓ ∈ BS p
  fil : ℓ ∈ BD.fil p 1
  act : ∀ g, BD.act g ℓ = ℓ + algebraMap ℤ_[p] _ (κ g) * BD.t (eps p)
  out : ℓ ∉ IntermediateField.adjoin ℚ_[p] (BC p : Set (BD p))

variable (p) in
lemma LogData.exists_data (gen : BSGen) : Nonempty (LogData p) := by
  obtain ⟨_,κ,ℓ,-,hc,hm,hf,ha,ho⟩ := gen p (eps p)
  exact ⟨κ,ℓ,hc,hm,hf,ha,ho⟩

variable {h : ℕ}

namespace LogData

variable (D : LogData p) (M : Model p)

def delta (h : ℕ) (g : GQp p) : M.C h := (D.κ g : ℚ_[p]) • M.tCycle h

lemma continuous_delta (h : ℕ) : Continuous (D.delta M h) :=
  ((continuous_algebraMap ℤ_[p] ℚ_[p]).comp D.cont).smul continuous_const

lemma homogeneous_delta [NeZero h] (g) : M.Homogeneous h (D.delta M h g) :=
  (M.tCycle_homogeneous h).smul _

lemma ev_delta (i : ZMod h) (g : GQp p) :
    evB M i (D.delta M h g) =
      algebraMap ℤ_[p] _ (D.κ g) * ((p : BD p)^i.val * BD.t (eps p)) := by
  rw [delta, map_smul, Algebra.smul_def,
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (BD p)]
  congr 1
  change M.toBD ((p : M.A)^i.val * M.t) = _
  rw [map_mul, map_pow, map_natCast, M.toBD_t]

lemma primitive (i : ZMod h) :
    ∃ a : BDPlus p, BD.inc p a ∈ BS p ∧
      ∀ g, ev M i (D.delta M h g) + onD g a = a := by
  obtain ⟨x,hx⟩ := (BD.fil_zero _).mp (BD.fil_anti p (show (0:ℤ) ≤ 1 by decide) D.fil)
  let a := -((p : BDPlus p)^i.val * x)
  have ha : BD.inc p a = -((p : BD p)^i.val * D.ℓ) := by
    rw [← hx, ← map_natCast (BD.inc p), ← map_pow, ← map_mul, ← map_neg]
  refine ⟨a, ?_, fun g => ?_⟩
  · rw [ha]
    exact neg_mem (mul_mem (pow_mem (natCast_mem _ _) _) D.mem)
  · apply BD.inj p
    have act : onB g D.ℓ = _ := D.act g
    rw [map_add, inc_ev, ev_delta, ← onB_inc, ha, map_neg, map_mul, map_pow, map_natCast, act,
      mul_add, mul_left_comm (algebraMap _ _ _) (_ ^ i.val), neg_add_rev, add_neg_cancel_left]

end LogData

/-- Algebra for the period matrix times monodromy exponential. -/
lemma ex_identity (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] [Algebra ℚ_[p] R]
    (σ : R →+* R) (a d : R) (H P X : Matrix n n R)
    (e : H * P.map σ = P) (nil : IsNilpotent X) (fix : X.map σ = X)
    (comm : Commute H X) (shift : d + σ a = a) :
    (ex p (d • X) * H) * (ex p (a • X) * P).map σ = ex p (a • X) * P := by
  rw [Matrix.map_mul, ex_map_matrix p σ (nil.smul a), mm_smul, fix,
    mul_assoc, ← mul_assoc H,
    (commute_ex p (comm.smul_right (σ a)) (nil.smul _)).eq, mul_assoc _ H, e,
    ← mul_assoc, ← ex_add p (((Commute.refl X).smul_left d).smul_right _)
      (nil.smul _) (nil.smul _), ← add_smul, shift]

variable {M : Model p} {G : OpenSubgroup (GQp p)}

structure Mono (w : n → ℤ) (W : G →* Matrix n n (M.E h)) (N : Matrix n n (M.E h)) : Prop where
  shift : ShiftHomog w w h N
  commute (g) : Commute (W g) N

def logTerm (D : LogData p) (N : Matrix n n (M.E h)) (g : GQp p) :=
  D.delta M h g • N.map (M.incl h)

def normal (D : LogData p) (W : G →* Matrix n n (M.E h))
    (N : Matrix n n (M.E h)) (g : G) :=
  ex p (logTerm D N g.val) * WC W g

variable [NeZero h] {w : n → ℤ} {W : G →* Matrix n n (M.E h)}

lemma h_pos : (1 : ℤ) ≤ h := by have := NeZero.pos h; omega

lemma IsBase.over (b : IsBase w W) : Over w W (WC W) where
  cont := b.contC
  balanced := b.balC
  trivial := b.strong.trivial
  gr g := (b.blockC g).part_eq

namespace Mono

variable {N : Matrix n n (M.E h)}

lemma positive (m : Mono w W N) : ShiftGE w w 1 N :=
  m.shift.ge.down h_pos

variable (D : LogData p)

omit [NeZero h] in
lemma shift_term (m : Mono w W N) (g) : ShiftHomog w w h (logTerm D N g) :=
  (m.shift.map _).smul _

lemma positive_term (m : Mono w W N) (g) : ShiftGE w w 1 (logTerm D N g) :=
  (m.shift_term D g).ge.down h_pos

lemma balanced (m : Mono w W N) (g) : Balanced w w (logTerm D N g) := by
  refine Balanced.of_homogeneous (m.shift_term D g) fun i j => ?_
  have := (D.homogeneous_delta M g).mul (M.incl_homogeneous (N i j))
  rw [add_zero] at this
  exact this

lemma cont_exp (m : Mono w W N) :
    Continuous (fun g => ex p (logTerm D N g)) := by
  obtain ⟨k,hk⟩ := (m.positive.map (M.incl h)).isNilpotent
  refine continuous_ex p (m := k) ((D.continuous_delta M h).smul continuous_const) fun x => ?_
  change (D.delta M h x • N.map (M.incl h))^k = 0
  rw [smul_pow, hk, smul_zero]

lemma strong (m : Mono w W N) (b : IsBase w W) : Strong (normal D W N) := by
  intro i
  obtain ⟨P,u,good,e⟩ := b.strong i
  obtain ⟨a,ha,ea⟩ := D.primitive M i
  let X := (N.map (M.incl h)).map (ev M i)
  have sx : ShiftGE w w 1 X := (m.positive.map _).map _
  have sa := sx.smul a
  refine ⟨ex p (a • X) * P, ((ex_tri p sa).unit_of_unip (ex_gr p sa)).mul u, ?_, fun g => ?_⟩
  · rw [Matrix.map_mul, ex_map_matrix p _ sa.isNilpotent]
    refine (ex_good p _ (sa.map _) (fun j k => ?_)).mul good
    rw [mm_smul, Matrix.smul_apply]
    have le : BC p ≤ BS p := le_sup_left
    exact (BS p).mul_mem ha (le ((M.incl_homogeneous (N j k)).toBD_mem i))
  · have fix : X.map (onD g.val) = X := by
      unfold X
      rw [← m_ev_on, b.fixed_map g]
    have comm : Commute ((WC W g).map (ev M i)) X :=
      ((m.commute g).map (M.incl h).mapMatrix).map (ev M i).mapMatrix
    rw [normal, Matrix.map_mul, ex_map_matrix p _ (m.positive_term D _).isNilpotent,
      logTerm, mm_smul]
    exact ex_identity p _ _ _ _ P X (e g) sx.isNilpotent fix comm (ea _)

lemma over_normal (m : Mono w W N) (b : IsBase w W) : Over w W (normal D W N) where
  cont := ((m.cont_exp D).comp continuous_subtype_val).mul b.contC
  balanced g := Balanced.mul
    (ex_mem p (Balanced.algebra M h w) (m.balanced D g.val) (m.positive_term D _).isNilpotent)
    (b.balC g)
  trivial := (m.strong D b).trivial
  gr g := by
    rw [normal, (b.blockC g).part_mul_right, ex_gr p (m.positive_term D _), one_mul]

lemma leading (m : Mono w W N) (b : IsBase w W) (g : G) :
    ShiftGE w w h (normal D W N g - WC W g) ∧
      shiftPart w w h (normal D W N g - WC W g) = logTerm D N g.val * WC W g := by
  let t := m.shift_term D g.val
  rw [normal, ← sub_one_mul]
  refine ⟨(ex_diff p h_pos t.ge).mul_zero (b.blockC g).ge, ?_⟩
  have e := (ex_tail p h_pos t.ge).part_zero (lt_add_one (h : ℤ))
  rw [shiftPart_sub, t.part_eq, sub_eq_zero] at e
  rw [(b.blockC g).part_mul_right, e]

end Mono

end OAI.NumberTheory.Transcendence.FF.Pmt
