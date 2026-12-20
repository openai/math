module

public import OAI.NumberTheory.ShaFiniteness.Arch.Pattern

/-!
# Binary schedule for the seed

The center position comes from a coarse-grid reading by adding a function
of the residual symbol. This requires logarithmically many binary steps. Each
step is of the form described in `Pattern`, with 0/1 multiplicity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Photon

open OAI.NumberTheory.RankCircuits EC

variable {d D : ℕ} [NeZero d] [NeZero D] (h : d ∣ D)

private lemma binary {α A : Type*} [AddCommGroup A] (P : ℕ → (α → A) → Prop)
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

private lemma binary_grid {k : ℕ} (hD : D ≤ 2^k)
    (P : ℕ → (Grid D → Grid D) → Prop) (hzero : P 0 0)
    (step : ∀ {n} {f : Grid D → Grid D}, P n f → ∀ (b : Grid D → ℤ), (∀ x, |b x| ≤ 1) →
      ∀ t, P (n+1) (fun x => f x + b x • t)) :
    P (2*k) id := by
  let e := Grid.ofPair (n := D)
  have h₁ := binary P step hzero k (fun x => (e.symm x).1.val)
    (fun x => (ZMod.val_lt _).trans_le hD) (e (1,0))
  have h₂ := binary P step h₁ k (fun x => (e.symm x).2.val)
    (fun x => (ZMod.val_lt _).trans_le hD) (e (0,1))
  rw [show 2*k = 0+k+k by omega]
  refine (congrArg (P _) ?_) ▸ h₂
  funext x
  apply e.symm.injective
  ext <;> simp

def residue (y : Grid D) : Grid D := y - Grid.inc h (snap h y)

lemma residue_add (y : Grid D) (q : Grid d) :
    residue h (y + Grid.inc h q) = residue h y := by
  simp only [residue, snap_add, map_add, add_sub_add_right_eq_sub]

def patternPerm (v : Grid D → Grid d) : Equiv.Perm (Grid D) where
  toFun y := y + Grid.inc h (-(v (residue h y)))
  invFun y := y + Grid.inc h (v (residue h y))
  left_inv y := by dsimp only; rw [residue_add, map_neg, neg_add_cancel_right]
  right_inv y := by dsimp only; rw [residue_add, map_neg, add_neg_cancel_right]

namespace Schedule

variable (r : Reg (Grid D)) (f : Grid D → Grid D) (b : Grid D → ℤ)

def pos (w : TapeBits) := Grid.inc h (snap h (r w)) + f (residue h (r w))

lemma pos_orbit : Orbit h (pos h r f) where
  loc := ⟨r.bits, fun _ _ hxy => by rw [pos, pos, r.dep hxy]⟩
  move q := by
    refine ⟨(r.gate (patternPerm h (fun _ => q)))⁻¹, fun w => ?_⟩
    rw [pos, pos, Reg.gate_inv_apply]
    change Grid.inc h (snap h (r w + Grid.inc h q)) + f (residue h (r w + Grid.inc h q)) = _
    rw [residue_add, snap_add, map_add, add_right_comm]

lemma pos_step (t : Grid D) :
    (fun w => pos h r f w + b (residue h (r w)) • t) =
      pos h r (fun x => f x + b x • t) := by funext; rw [pos, pos, add_assoc]

lemma patternPerm_inv (v : Grid D → Grid d) (x : Grid D) :
    (patternPerm h v)⁻¹ x = x + Grid.inc h (v (residue h x)) := rfl

def pattern : Pattern h h where
  start := pos h r f
  b w := b (residue h (r w))
  gate q := r.gate (patternPerm h (fun x => b x • q))
  orbit z := by rw [pos_step]; exact pos_orbit ..
  action q w := by
    rw [pos, pos, Reg.gate_inv_apply, patternPerm_inv, residue_add,
      snap_add, map_add, add_right_comm, map_zsmul]
  keep q w := by rw [Reg.gate_inv_apply, patternPerm_inv, residue_add]

end Schedule

open Schedule in
lemma schedule {k : ℕ} (hD : D ≤ 2^k) (r : Reg (Grid D))
    (P : ℕ → (TapeBits → Grid D) → Prop)
    (start : P 0 (fun w => Grid.inc h (snap h (r w))))
    (step : ∀ n (p : Pattern h h), (∀ q, (p.gate q).On r.bits) →
      (∀ w, |p.b w| ≤ 1) → P n p.start → ∀ t, P (n+1) (p.pos t)) :
    P (2*k) r := by
  rw [show (r : TapeBits → Grid D) = pos h r id by funext; simp [pos, residue]]
  refine binary_grid hD (fun n f => P n (pos h r f)) ?_ ?_
  · rw [show pos h r 0 = _ from funext (fun _ => add_zero _)]
    exact start
  · intro n f hf b hb t
    rw [← pos_step]
    exact step n (pattern h r f b) (fun q => r.gate_on _) (fun w => hb _) hf t

lemma coarse_orbit (r : Reg (Grid D)) : Orbit h (fun w => Grid.inc h (snap h (r w))) := by
  convert Schedule.pos_orbit h r 0 using 1
  funext; simp [Schedule.pos]

end OAI.NumberTheory.ShaFiniteness.Photon
