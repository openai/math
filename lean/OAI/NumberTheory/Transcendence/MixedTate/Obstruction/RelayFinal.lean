module

public import OAI.NumberTheory.Transcendence.MixedTate.Obstruction.RelaySpec
import OAI.NumberTheory.Transcendence.MixedTate.Obstruction.RelayStep
import OAI.NumberTheory.Transcendence.Tensor.Price.Basic

/-!
# Adaptive midpoint relay

Final ingredient for `Relay.Principle`, for P2 prop:obstruction.
Implements the price bisection in P2, tracking an ℓ¹ mass estimate
per row as well.
-/

namespace OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Relay

open Tensor

noncomputable section

namespace Single

variable {I A B : Type} [Fintype I]

/-! ## Serial composition of transfers -/

def serial (T : Gate I A) (U : Gate I B) : Gate I (A × B) :=
  fun ⟨⟨i, k⟩, ⟨a, b⟩, ⟨a', b'⟩⟩ =>
    ∑ j, T ((i, j), a, a') * U ((j, k), b, b')

theorem serial_expand {S : Type} [Fintype S] {T : S → Gate I A} {U : S → Bool → Gate I B}
    (hT : ∑ s, T s = idGate I A)
    (hU : ∀ s, ∑ e, U s e = idGate I B) :
    ∑ p : S × Bool, serial (T p.1) (U p.1 p.2) = idGate I (A × B) := by
  classical
  have step (s : S) :
      ∑ e, serial (T s) (U s e) = serial (T s) (idGate I B) := by
    rw [← hU s]
    funext ⟨⟨i, k⟩, ⟨a, b⟩, ⟨a', b'⟩⟩
    simp only [Finset.sum_apply, serial, Finset.mul_sum]
    exact Finset.sum_comm
  rw [Fintype.sum_prod_type]
  simp only [step]
  trans serial (idGate I A) (idGate I B)
  · rw [← hT]
    funext ⟨⟨i, k⟩, ⟨a, b⟩, ⟨a', b'⟩⟩
    simp only [Finset.sum_apply, serial, Finset.sum_mul]
    exact Finset.sum_comm
  funext ⟨⟨i, k⟩, ⟨a, b⟩, ⟨a', b'⟩⟩
  by_cases ha : a = a' <;> by_cases hb : b = b' <;>
    simp [serial, idGate, wire, ha, hb]

theorem mass_serial [Fintype A] [Fintype B] {T : Gate I A} {U : Gate I B} {r : ℝ}
    (hT : Mass T r) (hU : Mass U 1) :
    Mass (serial T U) (r * Fintype.card I) := by
  rintro i k ⟨a, b⟩
  simp only [serial, Int.cast_sum, Int.cast_mul]
  refine (Finset.sum_le_sum fun _ _ => norm_sum_le ..).trans ?_
  rw [Finset.sum_comm]
  trans ∑ _j : I, r
  · refine Finset.sum_le_sum fun j _ => ?_
    rw [Fintype.sum_prod_type]
    simp_rw [norm_mul, ← Finset.mul_sum]
    apply le_trans _ (hT i j a)
    exact Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right (norm_nonneg _) (hU j k b)
  · simp [mul_comm]

variable {u : Bool → Plane}

theorem price_serial [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    {T : Gate I A} {U : Gate I B} {x y z : Plane} {a b w : ℝ}
    (hT : Price T u x y a) (hU : Price U u y z b) (h : a + b ≤ w) :
    Price (serial T U) u x z w := by
  let M := ((Layout.wire x z I).prod (Layout.wire (u false) (u true) (A × B))).prod
    (Layout.atom y I)
  have hf : M.Local ((Layout.wire x y I).prod (Layout.wire (u false) (u true) A))
      (fun p => ((p.1.1.1, p.2), p.1.2.1.1, p.1.2.2.1)) :=
    fun _ _ _ e => ⟨⟨e.1.1.1, e.2⟩, fun h => by dsimp; exact congrArg Prod.fst (e.1.2.1 h),
      fun h => by dsimp; exact congrArg Prod.fst (e.1.2.2 h)⟩
  have hg : M.Local ((Layout.wire y z I).prod (Layout.wire (u false) (u true) B))
      (fun p => ((p.2, p.1.1.2), p.1.2.1.2, p.1.2.2.2)) :=
    fun _ _ _ e => ⟨⟨e.2, e.1.1.2⟩, fun h => by dsimp; exact congrArg Prod.snd (e.1.2.1 h),
      fun h => by dsimp; exact congrArg Prod.snd (e.1.2.2 h)⟩
  unfold Price at *
  refine (((hT.pull hf).mul (hU.pull hg)).contract.mono ?_).congr ?_
  · rw [bits_prod]; linarith only [h]
  · intro p; simp [serial]

/-- No excess charge for endpoint colocations, whatever the gate. -/
theorem same [Finite A] (T : Gate I A) (b : Bool) :
    Price T u (u b) (u b) 0 := by
  let L := (Layout.wire (u b) (u b) I).prod (Layout.wire (u false) (u true) A)
  cases b
  · have f : (L.prod (Layout.atom (u false) A)).At (u false)
        (fun p => (T (p.1.1, p.1.2.1, p.2) : ℂ)) := by
      intro x y e; dsimp
      have he : x.1.1 = y.1.1 := Prod.ext (e.1.1.1 rfl) (e.1.1.2 rfl)
      rw [he, e.1.2.1 rfl, e.2 rfl]
    have g : L.At (u true) (fun p => p.2.2) := fun _ _ e => e.2.2 rfl
    exact (f.tp.send g).mono (by rw [dist_comm, Gap, zero_add, add_zero])
  · have f : (L.prod (Layout.atom (u true) A)).At (u true)
        (fun p => (T (p.1.1, p.2, p.1.2.2) : ℂ)) := by
      intro x y e; dsimp
      have he : x.1.1 = y.1.1 := Prod.ext (e.1.1.1 rfl) (e.1.1.2 rfl)
      rw [he, e.1.2.2 rfl, e.2 rfl]
    have g : L.At (u false) (fun p => p.2.1) := fun _ _ e => e.2.1 rfl
    exact (f.tp.send g).mono (by rw [Gap, zero_add, add_zero])

/-! ## Price bisection

If we can transfer in either direction at a price interval, splitting
bisects that interval. Both sub-branches can keep the old bounds;
each gets a better bound in one direction, via the corresponding
factorization cut. With each such improvement all earlier work can
be priced at same-site positions, so even padding losses do not
accumulate.
-/

def Span (T : Gate I A) (c r : ℝ) : Prop :=
  ∀ (u : Bool → Plane) (b : Bool),
    Price T u (u b) (u (!b)) (Gap u * (signed b c + r + 1))

theorem across (u : Bool → Plane) (e : Bool) :
    dist (u e) (u (!e)) = Gap u := by
  cases e
  · rfl
  · exact dist_comm ..

section Prices
variable [Finite A] [Fintype B] [Nonempty A] [Nonempty B] {T : Gate I A} {c r : ℝ}

theorem bisect (h : Span T c r) (S : Split I B c) (e : Bool) :
    Span (serial T (S.T e)) (c - signed e (r / 2)) (r / 2) := by
  intro u b
  by_cases he : e = b
  · subst b
    refine price_serial (same T e)
      (S.price e u (u (!e)) (by rw [across, dist_self, add_zero])) ?_
    rw [across]
    cases e <;> dsimp [signed] <;> apply le_of_eq <;> ring
  · refine price_serial (h u b) (same _ (!b)) ?_
    have : e = (!b) := by cases e <;> cases b <;> (first | rfl | contradiction)
    rw [this]
    cases b <;> dsimp [signed, Bool.not] <;> apply le_of_eq <;> ring

/-- For the last split, move the output to a midpoint. -/
theorem bisect_last (h : Span T c r) (S : Split I B c) (e : Bool)
    (u : Bool → Plane) (y : Plane) (hy : ∀ b, dist (u b) y = Gap u / 2) :
    ∃ w : Bool → ℝ, w false + w true = Gap u * (r + 2) ∧
      ∀ b, Price (serial T (S.T e)) u (u b) y (w b) := by
  refine ⟨fun b => (if e = b then 0 else Gap u * (signed b c + r + 1)) +
    dist (u e) y * (signed e c + 1), ?_, fun b => ?_⟩
  · cases e <;> simp [signed, hy] <;> ring
  · dsimp only
    refine price_serial ?_ (S.price e u y (by rw [hy, hy]; ring)) le_rfl
    split
    next he =>
      subst b
      exact same T e
    next he =>
      have : e = (!b) := by cases e <;> cases b <;> (first | rfl | contradiction)
      rw [this]
      exact h u b

end Prices

/-! ## Iterating -/

structure Bundle (I : Type) [Fintype I] (t : ℕ) where
  C : Type
  [finC : Fintype C]
  [addC : AddCommGroup C]
  binary : ∀ x : C, x + x = 0
  J : Type
  [fin : Fintype J]
  [ne : Nonempty J]
  size : bits J = t
  T : J → Gate I C
  sum : ∑ j, T j = idGate I C
  mass : ∀ j, Mass (T j) ((Fintype.card I : ℝ) ^ t)

attribute [instance] Bundle.finC Bundle.addC Bundle.fin Bundle.ne

def base (I : Type) [Fintype I] : Bundle I 0 where
  C := Unit
  binary _ := rfl
  J := Unit
  size := by rw [bits_subsingleton, Nat.cast_zero]
  T _ := idGate I _
  sum := by simp
  mass _ := by
    intro i j _
    simp [idGate, wire]
    split <;> simp

variable {t p : ℕ}

def Bundle.step (d : Bundle I t) [Fintype B] [AddCommGroup B]
    (bin : ∀ b : B, b + b = 0) {c : d.J → ℝ}
    (S : ∀ j, Split I B (c j)) : Bundle I (t + 1) where
  C := d.C × B
  binary x := Prod.ext (d.binary _) (bin _)
  J := d.J × Bool
  size := by rw [bits_prod, d.size, bits_bool, Nat.cast_add, Nat.cast_one]
  T q := serial (d.T q.1) ((S q.1).T q.2)
  sum := serial_expand d.sum fun j => (S j).sum
  mass q := by
    rw [pow_succ]
    exact mass_serial (d.mass _) ((S q.1).mass _)

def radius (p t : ℕ) := (p : ℝ) / 2 ^ t

theorem width (p t : ℕ) : 0 ≤ radius p t := by unfold radius; positivity

theorem middle (hp : Fintype.card I = 2 ^ p) (t : ℕ) :
    ∃ (d : Bundle I t) (c : d.J → ℝ), ∀ j,
      |c j| + radius p t ≤ p ∧ Span (d.T j) (c j) (radius p t) := by
  induction t with
  | zero =>
      refine ⟨base I, fun _ => 0, fun j => ⟨by simp [radius], ?_⟩⟩
      change Span (idGate I Unit) 0 (radius p 0)
      intro u b
      refine (((tp_wire (u b) (u (!b)) I).tmul
        (tp_wire (u false) (u true) Unit)).mono ?_).congr ?_
      · have bitsI : bits I = p := by
          rw [bits_eq, hp]; norm_num [Real.logb_pow]
        have zg : signed b 0 = 0 := by cases b <;> simp [signed]
        rw [across, bitsI, zg, radius, pow_zero, div_one, ← Gap]
        linarith only [show 0 ≤ Gap u from dist_nonneg]
      · intro x
        simp [idGate, wire]
  | succ t ih =>
      obtain ⟨d, c, h⟩ := ih
      obtain ⟨B, _, _, bin, avail⟩ := exists_split I p hp
      let S (j) := (avail (c j) (by linarith only [(h j).1, width p t])).some
      refine ⟨d.step bin S, fun q => c q.1 - signed q.2 (radius p t / 2), ?_⟩
      rintro ⟨j, e⟩
      dsimp only
      rw [show radius p (t + 1) = radius p t / 2 from by
        unfold radius; rw [pow_succ]; ring]
      refine ⟨?_, bisect (h j).2 (S j) e⟩
      apply le_trans _ (h j).1
      have absE : |signed e (radius p t / 2)| = radius p t / 2 := by
        cases e <;> simp [signed, abs_of_nonneg (show 0 ≤ radius p t / 2 from by
          linarith only [width p t])]
      linarith only [abs_sub (c j) (signed e (radius p t / 2)), absE]

/-- Mean excess price loss is bounded per distance once 2 ^ t ≥ p; depth
(i.e., log split count) can be taken logarithmic in 2 + p. -/
theorem last (hp : Fintype.card I = 2 ^ p) (t : ℕ) :
    ∃ d : Bundle I (t + 1), ∀ j (u : Bool → Plane) (y : Plane),
      (∀ b, dist (u b) y = Gap u / 2) →
      ∃ w : Bool → ℝ, w false + w true = Gap u * (radius p t + 2) ∧
        ∀ b, Price (d.T j) u (u b) y (w b) := by
  obtain ⟨d, c, h⟩ := middle hp t
  obtain ⟨B, _, _, bin, avail⟩ := exists_split I p hp
  let S (j) := (avail (c j) (by linarith only [(h j).1, width p t])).some
  exact ⟨d.step bin S, fun ⟨j, e⟩ => bisect_last (h j).2 (S j) e⟩

/-- Frobenius bound. -/
theorem Bundle.energy (d : Bundle I t) (j) :
    ∑ x, ‖(d.T j x : ℂ)‖ ^ 2 ≤
      (Fintype.card I : ℝ) ^ (2 + 2 * t) * Fintype.card d.C := by
  rw [Fintype.sum_prod_type]
  trans ∑ _p : I × I, ∑ _a : d.C, ((Fintype.card I : ℝ) ^ t) ^ 2
  · refine Finset.sum_le_sum fun p _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ => ?_
    refine (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _).trans ?_
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (d.mass j p.1 p.2 a) 2
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul,
      Nat.cast_mul, pow_add, pow_mul']
    exact le_of_eq (by ring)

end Single

open Single

public theorem assemblyStep : Principle := by
  intro U hu I _ hI
  let t := Nat.clog 2 (U ^ 30)
  have short : (t : ℝ) ≤ U * 30 := by
    have : t ≤ U * 30 := by
      apply (Nat.clog_le_iff_le_pow (by decide)).mpr
      rw [pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    exact_mod_cast this
  have small : radius (U ^ 30) t ≤ 1 := by
    rw [radius, div_le_one (by positivity)]
    exact_mod_cast (Nat.le_pow_clog (show 1 < 2 by decide) (U ^ 30))
  have rooms : 2 + 2 * ((t : ℝ) + 1) ≤ (U : ℝ) ^ 2 := by
    nlinarith only [short, hu]
  obtain ⟨d, hd⟩ := last hI t
  refine ⟨{
    C := d.C
    binary := d.binary
    Branch := d.J
    size := by rw [d.size, Nat.cast_add, Nat.cast_one]; linarith only [rooms]
    T := d.T
    sum := d.sum
    energy := ?_
    price := ?_
  }⟩
  · intro j
    refine (d.energy j).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [hI, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    apply (mul_le_mul_of_nonneg_left rooms (by positivity)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (by linarith only [hu]) (by decide)
  · intro j u y hy diam
    obtain ⟨w, e, h⟩ := hd j u y hy
    refine ⟨fun b => Gap u * bits d.C + w b, ?_, h⟩
    change Gap u ≤ 10 at diam
    dsimp
    rw [← Gap]
    nlinarith only [e, hu, diam, mul_le_mul_of_nonneg_left small (show 0 ≤ Gap u from dist_nonneg)]

end
end OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Relay
