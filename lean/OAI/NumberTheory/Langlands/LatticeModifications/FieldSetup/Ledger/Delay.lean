module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Book
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Local
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Bounds

/-! Packetwise delay of a stop by whole turns. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
open ArithmeticShtukas.Pulse Tori

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {J : Type}
variable (L : S.Ledger J) (l : S.Scope p)

def delay (n : J → ℤ) (i : S.Leg) : ℤ :=
  l.v.val.inertiaDeg ℚ * L.assign 0 n i

variable {l} (T : l.Stop J) (n : J → ℤ)

def later : l.Stop J where
  x := (fun j => l.v.atom ^ (-(n j))) * T.x
  k := L.delay l n + T.k
  a := T.a
  s := T.s

variable (hv : l.v.val.ramIdx ℚ = 1)
include hv

lemma perm_delay (i) : l.perm ^ L.delay l n i = 1 := by
  rw [Scope.perm, Scope.theta, delay, zpow_mul, zpow_natCast, ← map_pow,
    ← l.v.order_arFrob hv, pow_orderOf_eq_one, map_one, one_zpow]

lemma perm_later (i) : l.perm ^ (L.later T n).k i = l.perm ^ T.k i := by
  rw [later]; dsimp
  rw [zpow_add, perm_delay L n hv, one_mul]

lemma fold_delay : fold L.η l.perm (L.delay l n) = L.η := by
  funext i
  rw [fold, perm_delay L n hv, shift_one]

lemma c_later : L.c (L.later T n) = L.c T := by
  funext i
  unfold c fold
  rw [perm_later L T n hv]

lemma D_later :
    L.D (L.later T n) = disp L.η l.perm (L.delay l n) + L.D T := by
  change disp _ _ (L.delay l n + T.k) = _
  rw [disp_add, fold_delay L n hv, D]

lemma fixed_delay :
    Tori.shift l.perm (disp L.η l.perm (L.delay l n)) =
      disp L.η l.perm (L.delay l n) := by
  rw [shift_disp, fold_delay L n hv]
  simp

lemma clocks_later (j) : clocks (L.later T n).x j =
    clocks T.x j + (l.v.val.inertiaDeg ℚ * (n j : ℝ)) * Digit.logP p := by
  simp [clocks, later, l.v.time_atom hv, Digit.logP]
  ring

lemma time_later (i) : L.time (L.later T n).x i =
    L.time T.x i + L.delay l n i * Digit.logP p := by
  unfold time delay assign
  cases L.packet i with
  | none => simp
  | some j => simpa [clocks] using clocks_later L T n hv j

variable {L T} {d d' : S.Dial}

lemma later_at (h : L.At T d d') : L.At (L.later T n) d d' := by
  have clock {a b : ℝ} {i}
      (e : a + L.time T.x i = b + T.k i * Digit.logP p) :
      a + L.time (L.later T n).x i = b + (L.later T n).k i * Digit.logP p := by
    rw [time_later L T n hv, ← add_assoc, e]
    simp only [later, Pi.add_apply, Int.cast_add]
    ring
  refine ⟨?_, h.ready, fun i => clock (h.t₁ i), fun i => clock (h.t₂ i),
    fun i => clock (h.t₃ i), h.power, fun i hi => clock (h.extra i hi)⟩
  intro i
  rw [perm_later L T n hv]
  exact h.reads i

open Filter
variable (L T)

lemma tendsto_later (j) :
    Tendsto (fun n : J → ℤ => clocks (L.later T n).x j) atTop atTop := by
  simp_rw [clocks_later L T _ hv]
  refine tendsto_atTop_add_const_left _ _ (Tendsto.atTop_mul_const ?_ ?_)
  · exact Digit.logP_pos _
  apply Tendsto.const_mul_atTop (by exact_mod_cast l.v.val.inertiaDeg_pos ℚ)
  apply tendsto_intCast_atTop_atTop.comp
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (fun _ : J => b)] with n hn
  exact hn j

variable {L}
lemma later_forward {B} (h : L.OK B) (hs : L.Static d) (w) [Finite J] :
    ∀ᶠ n : J → ℤ in atTop, (L.bands d w).Forward (clocks (L.later T n).x) := by
  have h0 := eventually_all.mpr (fun j =>
    (L.tendsto_later T hv j).eventually (eventually_ge_atTop (L.bands d w).size))
  exact h0.mono (fun n => (bands_good d h hs w).forward)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
