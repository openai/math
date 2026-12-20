module

public import OAI.NumberTheory.ShaAV.SF.Arch.Pattern

/- Modified from ShaFiniteness.Arch.Schedule; see also credits in ShaFiniteness. -/

/-!
# Binary schedule for the seed

The center position comes from a coarse-grid reading by adding a function
of the residual symbol. This requires logarithmically many binary steps. Each
step is of the form described in `PatternV`, with 0/1 multiplicity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Photon

open OAI.NumberTheory.RankCircuits

variable {dim d D : ℕ} [NeZero d] [NeZero D] (h : d ∣ D)

private lemma binaryV {α A : Type*} [AddCommGroup A] (P : ℕ → (α → A) → Prop)
    (step : ∀ {n} {f : α → A}, P n f → ∀ (b : α → ℤ), (∀ x, |b x| ≤ 1) →
      ∀ t, P (n+1) (fun x => f x + b x • t))
    {n : ℕ} {f : α → A} (hf : P n f)
    (k : ℕ) (m : α → ℕ) (hm : ∀ x, m x < 2^k) (t : A) :
    P (n+k) (fun x => f x + m x • t) := by
  induction k generalizing m t with
  | zero =>
    simpa [show ∀ x, m x = 0 by simpa using hm]
  | succ k ih =>
    have hb : ∀ x, |((m x % 2 : ℕ) : ℤ)| ≤ 1 := by intro x; rw [abs_le]; omega
    have p := ih (fun x => m x / 2)
      (fun x => by simpa [Nat.div_lt_iff_lt_mul (by decide : 0 < 2), ← pow_succ] using hm x)
      ((2:ℕ) • t)

    rw [show (fun x => f x + m x • t) =
        (fun x => f x + (m x / 2) • (2:ℕ) • t + ((m x % 2 : ℕ) : ℤ) • t) by
      funext x
      rw [natCast_zsmul, add_assoc, ← mul_smul, ← add_smul,
        show m x / 2 * 2 + m x % 2 = m x by omega]]
    exact step p _ hb t

private lemma binary_gridV {k : ℕ} (hD : D ≤ 2^k)
    (P : ℕ → (GridV dim D → GridV dim D) → Prop) (hzero : P 0 0)
    (step : ∀ {n} {f : GridV dim D → GridV dim D}, P n f → ∀ (b : GridV dim D → ℤ), (∀ x, |b x| ≤ 1) →
      ∀ t, P (n+1) (fun x => f x + b x • t)) :
    P (2*dim*k) id := by
  let e := GridV.ofCoord (n := D) (dim := dim)
  let f (s : Finset (Fin (2*dim))) (x : GridV dim D) :=
    e (fun j => if j ∈ s then e.symm x j else 0)
  have good (s) : P (s.card*k) (f s) := by
    induction s using Finset.induction with
    | empty =>
      rw [show f ∅ = 0 by funext; simp [f, ← Pi.zero_def]]
      simpa
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, add_mul, one_mul]
      have next := binaryV P step ih k (fun x => (e.symm x i).val)
        (fun x => (ZMod.val_lt _).trans_le hD)
        (e (fun j => if j = i then 1 else 0))
      convert next using 1
      funext x
      apply e.symm.injective
      funext j
      by_cases h : j = i
      · subst j
        simp only [f, map_add, map_nsmul, e.symm_apply_apply, Pi.add_apply, Pi.smul_apply]
        simp [hi]
      · simp [f, h]
  simpa [show f Finset.univ = id by funext; simp [f]] using good Finset.univ

def residueV (y : GridV dim D) : GridV dim D := y - GridV.inc h (snapV h y)

lemma residue_addV (y : GridV dim D) (q : GridV dim d) :
    residueV h (y + GridV.inc h q) = residueV h y := by
  simp only [residueV, snap_addV, map_add, add_sub_add_right_eq_sub]

def patternPermV (v : GridV dim D → GridV dim d) : Equiv.Perm (GridV dim D) where
  toFun y := y + GridV.inc h (-(v (residueV h y)))
  invFun y := y + GridV.inc h (v (residueV h y))
  left_inv y := by dsimp only; rw [residue_addV, map_neg, neg_add_cancel_right]
  right_inv y := by dsimp only; rw [residue_addV, map_neg, add_neg_cancel_right]

namespace ScheduleV

variable (r : Reg (GridV dim D)) (f : GridV dim D → GridV dim D) (b : GridV dim D → ℤ)

def pos (w : TapeBits) := GridV.inc h (snapV h (r w)) + f (residueV h (r w))

lemma pos_orbit : OrbitV h (pos h r f) where
  loc := ⟨r.bits, fun _ _ hxy => by rw [pos, pos, r.dep hxy]⟩
  move q := by
    refine ⟨(r.gate (patternPermV h (fun _ => q)))⁻¹, fun w => ?_⟩
    rw [pos, pos, Reg.gate_inv_apply]
    change GridV.inc h (snapV h (r w + GridV.inc h q)) + f (residueV h (r w + GridV.inc h q)) = _
    rw [residue_addV, snap_addV, map_add, add_right_comm]

lemma pos_step (t : GridV dim D) :
    (fun w => pos h r f w + b (residueV h (r w)) • t) =
      pos h r (fun x => f x + b x • t) := by funext; rw [pos, pos, add_assoc]

lemma patternPerm_inv (v : GridV dim D → GridV dim d) (x : GridV dim D) :
    (patternPermV h v)⁻¹ x = x + GridV.inc h (v (residueV h x)) := rfl

def pattern : PatternV dim h h where
  start := pos h r f
  b w := b (residueV h (r w))
  gate q := r.gate (patternPermV h (fun x => b x • q))
  orbit z := by rw [pos_step]; exact pos_orbit ..
  action q w := by
    rw [pos, pos, Reg.gate_inv_apply, patternPerm_inv, residue_addV,
      snap_addV, map_add, add_right_comm, map_zsmul]
  keep q w := by rw [Reg.gate_inv_apply, patternPerm_inv, residue_addV]

end ScheduleV

open ScheduleV in
lemma scheduleV {k : ℕ} (hD : D ≤ 2^k) (r : Reg (GridV dim D))
    (P : ℕ → (TapeBits → GridV dim D) → Prop)
    (start : P 0 (fun w => GridV.inc h (snapV h (r w))))
    (step : ∀ n (p : PatternV dim h h), (∀ q, (p.gate q).On r.bits) →
      (∀ w, |p.b w| ≤ 1) → P n p.start → ∀ t, P (n+1) (p.pos t)) :
    P (2*dim*k) r := by
  rw [show (r : TapeBits → GridV dim D) = pos h r id by funext; simp [pos, residueV]]
  refine binary_gridV hD (fun n f => P n (pos h r f)) ?_ ?_
  · rw [show pos h r 0 = _ from funext (fun _ => add_zero _)]
    exact start
  · intro n f hf b hb t
    rw [← pos_step]
    exact step n (pattern h r f b) (fun q => r.gate_on _) (fun w => hb _) hf t

lemma coarse_orbitV (r : Reg (GridV dim D)) : OrbitV h (fun w => GridV.inc h (snapV h (r w))) := by
  convert ScheduleV.pos_orbit h r 0 using 1
  funext; simp [ScheduleV.pos]

end OAI.NumberTheory.ShaFiniteness.Photon
