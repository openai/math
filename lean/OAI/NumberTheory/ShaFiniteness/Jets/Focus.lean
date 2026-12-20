module
public import OAI.NumberTheory.ShaFiniteness.Jets.Gain
public import OAI.NumberTheory.ShaFiniteness.Jets.Rank

/-!
## Off-diagonal concentration by displacement

Work at an archimedean embedding. To bound the interaction from source
points far from a target disk into that disk, change poles by multiplying by a
power of an x-coordinate centered very close to the disk center. This multiplier
is much larger on the target disk than at the far points. Its polar degree
controls the rank cost. Thus this block of the transfer is small up to low rank.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC Jet FF Filter Classical

variable {E : Geo} {d j k : ℕ} [NeZero d] {H : Packet E d j}
  {P Q Z : Pt}

namespace Packet

/-- A cleared test (also considered with probe length 1). -/
def test (H : Packet E d j) (P : Pt) (m : ℕ) [NeZero m] (k) : Matrix (Leaf d j k) (Leaf d j k) ℂ :=
  (m:ℂ)^j • flat (H.transfer ((Chart.scaled E P m).jet k))

variable (m : ℕ) [NeZero m]

lemma test_displace (h : H.Clear P) {f : FF E} (hf : RegularGrid d 0 f)
    (hf' : UnitGrid d P f) {D : Divisor} (hD : 0 ≤ D) (hfD : f.Fits D) :
    (H.test P m k - flat (((Chart.scaled E P m).jet k).mult d j f⁻¹) * H.test P m k *
        flat ((Read.constantAt E 0 _).mult d j f)).rank ≤ (Divisor.degree D).toNat * k := by
  unfold test
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, ← map_mul, ← map_mul, ← map_sub]
  apply (rank_scalar ..).trans
  exact (H.move_poles H h h _ hD (by simpa using hfD) hf hf').flat_rank

end Packet

/-- Numerical settings for local concentration. -/
structure Focus (E : Geo) where
  e : AutC
  b : ℝ
  pos : 0 < b
  small : b ≤ 1

namespace Focus

variable (F : Focus E)

abbrev w : World := .inf F.e
abbrev s : ℝ := E.slack F.w
lemma two : 2 ≤ F.s := by simp [s,w]

def r := F.b / F.s ^ 40

lemma r_pos : 0 < F.r := by unfold r; mist only [F.pos,F.two]
lemma r_tiny : F.r * F.s ^ 32 ≤ 1 := by unfold r; mist only [F.small,F.two]

def disk (P : Pt) : Disk E F.w :=
  ⟨P,F.r,F.r_pos,by mist only [F.r_tiny,F.r_pos,F.two] unfold [s]⟩

lemma tiny (P) : (F.disk P).Tiny := F.r_tiny

lemma pole (P Q : Pt) (d : ℕ) [NeZero d] :
    ∃ Z ∈ F.disk Q, UnitGrid d P (shift (-Z) (x E)) ∧ UnitGrid d 0 (shift (-Z) (x E)) := by
  have hx : ∀ᶠ X in cofinite, (x E).Jump X 0 :=
    (generic_ne (jump_x E).ne).mono fun _ => jump_zero_iff.mpr
  have good (P : Pt) : ∀ᶠ Z in (F.disk Q).shell, UnitGrid d P (shift (-Z) (x E)) := by
    unfold UnitGrid
    rw [eventually_all]
    intro t
    simp only [jump_shift]
    have : Tendsto (fun Z => P+t.val + -Z) cofinite cofinite :=
      Function.Injective.tendsto_cofinite (fun _ _ h => by simpa using h)
    exact (this.eventually hx).filter_mono (F.disk Q).generic
  exact ((F.disk Q).near.and ((good P).and (good 0))).exists

def outer := F.s ^ 10 / F.b ^ 2
def inner := F.b ^ 2 / F.s ^ 20

lemma outer_bound (hz : Z ∈ F.disk Q) (hp : F.b / 2 ≤ E.rho F.w (P-Q)) :
    (F.disk P).Holds (shift (-Z) (x E)) F.outer := by
  have far X (hx : X ∈ F.disk P) : F.b ≤ E.rho F.w (X+-Z) * F.s ^ 3 := by
    change E.rho F.w (X-P) < F.r at hx
    change E.rho F.w (Z-Q) < F.r at hz
    rw [show P-Q = (X+-Z) + (Z-Q) - (X-P) by abel] at hp
    mist only [hx,hz,hp,F.two] unfold [r,s]
  constructor
  · intro X hx
    rw [reg_shift]
    exact reg_x (by mist only [far X hx,F.pos])
  · intro X hx
    rw [eval_shift]
    mist only [far X hx,F.pos,x_upper E F.w (X+-Z)] unfold [outer,s]

lemma inner_bound (hz : Z ∈ F.disk Q) (hp : E.rho F.w (P-Q) ≤ F.r) :
    (F.disk P).Holds (shift (-Z) (x E))⁻¹ F.inner := by
  rw [← map_inv₀]
  have both X (hx : X ∈ F.disk P) :
      (x E)⁻¹.Reg (X+-Z) ∧ F.w.v ((x E)⁻¹.eval (X+-Z)) ≤ F.inner := by
    rcases eq_or_ne (X+-Z) 0 with e|hne
    · rw [e]
      have hv := (jump_x E).inv.van
      exact ⟨hv.reg (by decide), by
        rw [(hv.mono (by decide : (1:ℤ) ≤ - -2)).eval_eq]
        mist only unfold [inner,s]⟩
    have h : E.rho F.w (X+-Z) * F.s ^ 38 ≤ F.b := by
      change E.rho F.w (X-P) < F.r at hx
      change E.rho F.w (Z-Q) < F.r at hz
      rw [show X+-Z = (X-P) + (P-Q) - (Z-Q) by abel]
      mist only [hx,hz,hp,F.two] unfold [r,s]
    have ht : E.rho F.w (X+-Z) * E.slack F.w ^ 32 < 1 := by
      mist only [h,F.small,F.two] unfold [s]
    refine ⟨(xy_jump hne ht).1.inv.reg, ?_⟩
    rw [eval_inv]
    mist only [h,x_lower hne ht] unfold [inner,s]
  exact ⟨fun hx => (reg_shift ..).mpr (both _ hx).1,
    fun hx => by rw [eval_shift]; exact (both _ hx).2⟩

variable (m : ℕ) [NeZero m]

def cost (m : ℕ) := (F.s ^ 14 / F.r) * m

lemma cost_big : E.slack F.w ^ 14 / F.r ≤ F.cost m := by
  have : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  mist only [this,F.r_pos] unfold [cost,s]

lemma cost_one : 1 ≤ F.cost m := by
  mist only [F.cost_big m,F.r_pos,F.r_tiny] unfold [s]

lemma gain (P) : (F.disk P).half.Gain ((Chart.scaled E P m).jet k) (F.cost m ^ k) := by
  apply Disk.Price.gain _ (F.cost_one m)
  apply (Chart.scaled_price m (F.tiny P).half).mono
  rw [Disk.half_r, World.inf_nat]
  change E.slack F.w ^ 13 / (F.r / F.w.loss 2) * _ ≤ _
  mist only [F.r_pos] unfold [cost,s]

lemma shift_bound (P T) {f : FF E} {B} (hf : (F.disk (P+T)).Holds f B) :
    (F.disk P).Holds (shift T f) B := by
  apply hf.shift
  simp [Disk.mem_iff,disk]

private lemma product {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (i j)
    {a b : ℝ} (ha : ∀ k, F.w.v (A i k) ≤ a) (hb : ∀ k, F.w.v (B k j) ≤ b) :
    F.w.v ((A*B) i j) ≤ Fintype.card ι * (a*b) := by
  have ha0 := (F.w.v.nonneg _).trans (ha i)
  have hb0 := (F.w.v.nonneg _).trans (hb i)
  rw [Matrix.mul_apply, ← Finset.card_univ]
  exact F.w.v_sum _ _ (mul_nonneg ha0 hb0) (fun k _ =>
    by rw [map_mul]; exact mul_le_mul (ha k) (hb k) (F.w.v.nonneg _) ha0)

def error (m j k n : ℕ) (N C : ℝ) :=
  N * ((N * ((F.inner ^ n * F.cost m ^ j * F.cost m ^ k) * C)) *
    (F.outer ^ n * F.cost m ^ j * 1))

lemma approximate (h : H.Clear P) (Q) (n : ℕ) {C : ℝ}
    (hc : ∀ i j, F.w.v (H.test P m k i j) ≤ C) :
    ∃ M : Matrix (Leaf d j k) (Leaf d j k) ℂ,
      M.rank ≤ (n*2)*k ∧
      ∀ i l, E.rho F.w (P + i.1.1.val - Q) ≤ F.r →
        F.b / 2 ≤ E.rho F.w (l.1.1.val - Q) →
        F.w.v (H.test P m k i l - M i l) ≤ F.error m j k n (Fintype.card (Leaf d j k)) C := by
  obtain ⟨Z,hz,hP,h0⟩ := F.pole P Q d
  let f := (shift (-Z) (x E)) ^ n
  have hf : f.Fits (n • (2 : ℕ) • Divisor.atom Z) := by
    apply Fits.pow
    intro T
    rw [van_shift]
    simpa [Divisor.atom_apply, ← sub_eq_add_neg, sub_eq_zero] using fits_x E (T-Z)
  have hfP : UnitGrid d P f := fun t => ((hP t).pow n).congr (mul_zero _)
  have hd := Packet.test_displace (k := k) m h (fun t => (h0 t).reg.power n) hfP
    (smul_nonneg (Nat.zero_le _) (smul_nonneg (Nat.zero_le _) (Divisor.atom_nonneg _))) hf
  have he : (Divisor.degree (n • (2:ℕ) • Divisor.atom Z)).toNat = n * 2 := by
    rw [map_nsmul, map_nsmul, Divisor.degree_atom, nsmul_eq_mul, nsmul_eq_mul, mul_one,
      ← Nat.cast_mul, Int.toNat_natCast]
  rw [he] at hd
  refine ⟨_,hd,?_⟩
  intro i l hi hl
  rw [Matrix.sub_apply, sub_sub_cancel]
  apply F.product
  · intro p
    apply F.product _ _ _ _ _ (fun k => hc k p)
    intro q
    apply (F.gain m P).mult (F.tiny P) (F.cost_big m)
    left
    apply F.shift_bound
    rw [show f⁻¹ = _ from (inv_pow _ n).symm]
    exact (F.inner_bound hz hi).pow n
  · intro p
    apply (Disk.gain_constant (F.disk 0).half.mem).mult (F.tiny 0) (F.cost_big m)
    right
    apply F.shift_bound
    rw [zero_add]
    exact (F.outer_bound hz hl).pow n

end Focus
end OAI.NumberTheory.ShaFiniteness.Jets
