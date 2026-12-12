module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.JetDesign
public import OAI.NumberTheory.Transcendence.MumfordTate.L.JetModerate
public import OAI.NumberTheory.Transcendence.Curves.Continuation.Parameters

/-!
# Parameters for one job on the tape

Still independent of the payload. `Request` fixes the target precision
and rank fraction. We will have a `Ticket` (budgets and license for using
localization) at every sufficiently long jet length.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L.Jet

open Curves Curves.Kernel Metric
open Real (exp)

open Continuation (Room pathLen)

structure Request (B : Base) (R r k b H : ℝ) (q : ℕ) (u : ℕ → B.Loop) (t : Tape qbar)
    (K ρ X N : ℝ) : Prop extends Design B R r k b H q u t where
  K1 : 1 ≤ K
  rpos' : 0 < ρ
  r1 : ρ ≤ 1
  xeq : X = H*K/ρ
  Neq : N = X^100

variable {B : Base} {R r k b H : ℝ}
variable {q : ℕ} {u : ℕ → B.Loop} {t : Tape qbar}
variable {K ρ X N L Y : ℝ} {n d m h : ℕ}

namespace Request

variable (p : Request B R r k b H q u t K ρ X N)
include p


lemma HK : H*K ≤ X := by
  rw [p.xeq]
  exact le_div_self (mul_nonneg (zero_le_one.trans p.H1) (zero_le_one.trans p.K1)) p.rpos' p.r1

lemma HX : H ≤ X := (le_mul_of_one_le_right (zero_le_one.trans p.H1) p.K1).trans p.HK

lemma KX : K ≤ X := (le_mul_of_one_le_left (zero_le_one.trans p.K1) p.H1).trans p.HK

lemma bX : b ≤ X := p.bH.trans p.HX
lemma Xg : 10000 ≤ X := p.bg.trans p.bX
lemma X1 : 1 ≤ X := p.H1.trans p.HX
lemma Xpos : 0 < X := one_pos.trans_le p.X1
lemma XN : X ≤ N := by rw [p.Neq]; exact le_self_pow₀ p.X1 (by decide)
lemma N20 : X^20 ≤ N := by rw [p.Neq]; exact pow_le_pow_right₀ p.X1 (by decide)
lemma Npos : 0 < N := p.Xpos.trans_le p.XN

lemma rank_fraction (m : ℕ) : 2 * (m / X) ≤ ρ * m := by
  have h : 2 ≤ ρ * X := by
    rw [p.xeq, mul_div_cancel₀ _ p.rpos'.ne']
    exact ((by norm_num : (2:ℝ) ≤ 10000).trans (p.bg.trans p.bH)).trans
      (le_mul_of_one_le_right (zero_le_one.trans p.H1) p.K1)
  rw [← mul_div_assoc, div_le_iff₀ p.Xpos, mul_right_comm ρ]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- Allowance for common alphabet. -/
lemma quick {w : B.Loop} (hw : Short r ⌈X^20⌉₊ w) : Quick N w :=
  hw.mono p.rpos (p.rk.trans (p.bk.trans (p.bX.trans p.XN))) (Nat.ceil_mono p.N20)

/-- Sufficient room for localization. -/
lemma enough (hn : n = (q+1)*(100+2*t.depth)) :
    1000 * k * (n+1) ≤ X := by
  have hb := p.bpos
  have bd := p.special.depth_le
  have en : (n+1 : ℝ) ≤ 10*b^2 := by
    rw [hn]; push_cast
    have h1 := mul_le_mul
      (show q+1 ≤ 2*b by linarith only [p.bg,p.qb])
      (show 100+2*t.depth ≤ 3*b by linarith only [p.bg,bd])
      (by positivity) (by positivity)
    linarith only [h1, one_le_pow₀ (n := 2) p.b1]
  calc
    _ ≤ 1000 * b * (10 * b^2) := by
      gcongr
      exact p.bk
    _ = 10000 * b^3 := by ring
    _ ≤ b * b^3 := mul_le_mul_of_nonneg_right p.bg (by positivity)
    _ ≤ b^100 := by rw [← pow_succ']; exact pow_le_pow_right₀ p.b1 (by decide)
    _ ≤ X := p.reserve.trans p.HX

end Request

structure Ticket (B : Base) (R r k b H : ℝ) (q : ℕ) (u : ℕ → B.Loop) (t : Tape qbar)
    (K ρ X N : ℝ) (d : ℕ) (L : ℝ) (n m : ℕ) (Y : ℝ) (h : ℕ) : Prop
    extends Request B R r k b H q u t K ρ X N where
  cut : N ≤ L
  long : L ≤ m
  n_eq : n = (q+1) * (100 + 2*t.depth)
  room : Room k X Y n m h
  license : License B d L (m/L) r Y h n

open Filter in
theorem Request.tickets [ModerateClaim]
    (p : Request B R r k b H q u t K ρ X N) (d : ℕ) :
    ∃ L, N ≤ L ∧ ∀ m : ℕ, L ≤ m → ∃ n Y h, Ticket B R r k b H q u t K ρ X N d L n m Y h := by
  have hx := p.Xpos
  have rX := p.rk.trans (p.bk.trans p.bX)
  have rpm : r ≤ exp (X^20) :=
    rX.trans ((le_self_pow₀ p.X1 (by decide)).trans (le_trans
      (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)))
  obtain ⟨T,hT⟩ := extension_threshold (p.geom.toGeometry.mono rpm) d
  obtain ⟨L,hN,hX,hTest,hT0⟩ := ((eventually_ge_atTop N).and
    ((eventually_ge_atTop (1000 * X^20)).and
    ((eventually_ge_atTop (exp (X^20)^30 + 2)).and
    (eventually_ge_atTop (T * X^20))))).exists
  have hL := p.Npos.trans_le hN
  refine ⟨L,hN,fun m hm => ?_⟩
  let n := (q+1)*(100+2*t.depth)
  obtain ⟨Y,h,rw⟩ := Room.exists_room (t := n) p.k1 (p.enough rfl)
    (p.N20.trans (hN.trans hm))
  have test_le : testRadius r Y ≤ exp (X^20) :=
    Real.exp_le_exp.mpr (p.k_eq ▸ rw.testing)
  have large : m / X^20 ≤ (h:ℝ) := by
    have pn : 1 ≤ (pathLen k Y n:ℝ) := by
      exact_mod_cast (show 1 ≤ pathLen k Y n from by unfold pathLen; omega)
    have le : 2 * (m / X^20) ≤ h/100 :=
      (le_mul_of_one_le_left (by positivity) pn).trans rw.charge
    linarith only [le, Nat.cast_nonneg (α := ℝ) h]
  have bigT : T ≤ (h:ℝ) :=
    ((le_div_iff₀ (by positivity)).mpr (hT0.trans hm)).trans large
  have ms : m / L ≤ (m / X^20)/1000 := by
    rw [div_div, mul_comm]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hX
  refine ⟨n,Y,h,p,hN,hm,rfl,rw,p.geom,rw.one_le_Y,rX.trans (p.XN.trans hN),?_,?_,?_,?_,?_⟩
  · refine le_trans ?_ (Nat.ceil_mono (p.N20.trans hN))
    rw [← p.k_eq]
    refine le_trans ?_ rw.length
    unfold pathLen; omega
  · linarith only [ms, large]
  · rw [← p.k_eq]
    refine le_trans ?_ rw.slope
    linarith only [ms, show 0 ≤ m / X^20 by positivity]
  · exact (add_le_add (pow_le_pow_left₀ (testRadius_pos ..).le test_le _) le_rfl).trans hTest
  · exact hT (testRadius_pos ..) test_le bigT (bigT.trans
      ((le_mul_of_one_le_left (Nat.cast_nonneg _) rw.one_le_Y).trans
      (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))))

namespace Ticket

variable (τ : Ticket B R r k b H q u t K ρ X N d L n m Y h)
include τ

lemma XL : X ≤ L := τ.XN.trans τ.cut
lemma Lpos : 0 < L := τ.Xpos.trans_le τ.XL
lemma L1 : 1 ≤ L := τ.X1.trans τ.XL
lemma m1 : (1:ℝ) ≤ m := τ.L1.trans τ.long
lemma growth : m/L ≤ (m:ℝ) := div_le_self (Nat.cast_nonneg _) τ.L1
lemma growth0 : 0 ≤ m/L := div_nonneg (by positivity) τ.Lpos.le
lemma depth : 100 + 2*t.depth ≤ n := by
  rw [τ.n_eq]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
lemma n100 : 100 ≤ n := (Nat.le_add_right ..).trans τ.depth
lemma n1 : 1 ≤ n := (by decide : 1 ≤ 100).trans τ.n100

lemma packet [KernelClaim] : Nonempty (Packet B.poles r Y h) :=
  KernelClaim.packet τ.geom.toGeometry τ.room.one_le_Y τ.room.hlarge

lemma pathQ {x} {p : πpath B.anchor x} (hp : Short r n p) :
    Short L ⌈L⌉₊ p :=
  hp.mono τ.rpos τ.license.rle ((Nat.le_add_right ..).trans τ.license.nle)

lemma quick_goal {i} (hi : i < q) : Quick L (u i) :=
  (τ.loops i hi).mono τ.pos (τ.Rr.trans τ.license.rle)

end Ticket


/-- Alphabet supports all itineraries required in the path argument. -/
structure AlphabetReady (A : Alphabet B) (q : ℕ) (r X N : ℝ) : Prop where
  count : (Fintype.card A.Tag:ℝ) ≤ exp N
  quick (a i) : Quick N (A.out a i) ∧ Quick N (A.inp a i)
  support (f g : ℕ → B.Loop) :
    (∀ i < q, Short r ⌈X^20⌉₊ (f i) ∧ Short r ⌈X^20⌉₊ (g i)) →
    ∃ a, ∀ i < q, A.out a i = f i ∧ A.inp a i = g i

theorem Request.alphabet [CarrierClaim] (p : Request B R r k b H q u t K ρ X N) :
    ∃ A : Alphabet B, AlphabetReady A q r X N := by
  let S := {w : B.Loop | Short r ⌈X^20⌉₊ w}
  let : Fintype S := (finite_short ..).fintype
  have hx := p.Xpos
  have sc : (Fintype.card S:ℝ) ≤ exp (⌈X^20⌉₊ * ((2000:ℕ)*X)) := by
    rw [Real.exp_nat_mul, Real.exp_nat_mul, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
    refine (ncard_short p.geom.toGeometry ..).trans (pow_le_pow_left₀ (pow_nonneg p.rpos.le _)
      (pow_le_pow_left₀ p.rpos.le ?_ _) _)
    linarith only [p.rk, p.bk, p.bX, Real.add_one_le_exp X]
  let base : S := ⟨.refl _, (Short.refl p.geom.anchor).mono_length (Nat.zero_le _)⟩
  let tag := Fin q → S × S
  let pt (j : tag) (i) := if h : i < q then j ⟨i,h⟩ else (base,base)
  refine ⟨{ Tag := tag, finite := inferInstanceAs (Fintype (Fin q → S × S)),
             out := fun j i => (pt j i).1.val, inp := fun j i => (pt j i).2.val }, ?_,
    fun j i => ⟨p.quick (pt j i).1.property, p.quick (pt j i).2.property⟩,
    fun f g h => ⟨fun i => (⟨_, (h _ i.isLt).1⟩, ⟨_, (h _ i.isLt).2⟩),
      fun i hi => by simp [pt, hi]⟩⟩
  change (Fintype.card (Fin q → S × S) : ℝ) ≤ exp N
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Nat.cast_pow, Nat.cast_mul]
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul sc sc (by positivity)
    (Real.exp_nonneg _)) q).trans ?_
  rw [← Real.exp_add, ← Real.exp_nat_mul, Real.exp_le_exp, p.Neq, ← two_mul]
  have ce : (⌈X^20⌉₊:ℝ) ≤ 2 * X^20 := by
    linarith only [Nat.ceil_lt_add_one (pow_nonneg hx.le 20), one_le_pow₀ (n := 20) p.X1]
  calc
    _ ≤ X * (2 * ((2 * X^20)*((2000:ℕ)*X))) := by
      gcongr
      exact p.qb.trans p.bX
    _ = 8000 * X^22 := by push_cast; ring
    _ ≤ X * X^22 := mul_le_mul_of_nonneg_right (by linarith only [p.Xg]) (by positivity)
    _ ≤ X^100 := by rw [← pow_succ']; exact pow_le_pow_right₀ p.X1 (by decide)


/-! ## Absorption of local costs -/

/-- Generous allowance for one operation. -/
def purse (b : ℝ) (m : ℕ) := b^4*m

namespace Ticket

variable (τ : Ticket B R r k b H q u t K ρ X N d L n m Y h)
include τ

lemma Xm : 10000*m ≤ X*m := mul_le_mul_of_nonneg_right τ.Xg (by positivity)
lemma km : 10000*m ≤ k*m := mul_le_mul_of_nonneg_right τ.kg (by positivity)
lemma Km : K*m ≤ X*m := mul_le_mul_of_nonneg_right τ.KX (by positivity)

lemma pk : 1000*(k*m) ≤ purse b m := by
  rw [purse, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (mul_le_mul ((by norm_num : (1000:ℝ) ≤ 10000).trans τ.bg)
    τ.bk τ.kpos.le τ.bpos.le).trans (by rw [← pow_two]; exact pow_le_pow_right₀ τ.b1 (by decide))

lemma pm : m ≤ purse b m := by linarith only [τ.pk, τ.km, τ.m1]
lemma p0 : 0 ≤ purse b m := (by positivity : (0:ℝ) ≤ m).trans τ.pm

lemma total : 1000 * purse b m * (q+1) ≤ H*m := by
  rw [purse, ← mul_assoc _ _ (m:ℝ), mul_right_comm _ (m:ℝ)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc
    _ ≤ 1000 * b^4 * (2*b) :=
      mul_le_mul_of_nonneg_left (by linarith only [τ.b1, τ.qb]) (by positivity)
    _ = 2000 * b^5 := by ring
    _ ≤ b * b^5 := mul_le_mul_of_nonneg_right (by linarith only [τ.bg]) (pow_nonneg τ.bpos.le _)
    _ ≤ H := by rw [← pow_succ']; exact (pow_le_pow_right₀ τ.b1 (by decide)).trans τ.reserve


lemma wh : 1000 * purse b m ≤ H*m :=
  (le_mul_of_one_le_right (mul_nonneg (by norm_num) τ.p0)
    (le_add_of_nonneg_left (by positivity))).trans τ.total

lemma HX_m : H*m ≤ X*m := mul_le_mul_of_nonneg_right τ.HX (by positivity)
lemma wx : 1000 * purse b m ≤ X*m := τ.wh.trans τ.HX_m

lemma budget (σ : qbar →+* ℂ) : (t.map σ).Budget q b b where
  min := τ.b1
  depth_le := τ.special.depth_le
  size_le j _ := τ.special.size_le j
  nonneg := τ.bpos.le
  centers i _ j _ := (τ.special.arch σ i j).trans <|
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

lemma shifts {i} (hi : i < q) (σ : qbar →+* ℂ) :
    Paid (purse b m) ((t.map σ).shifts m i t.depth) := by
  refine ((τ.budget σ).shifts m hi le_rfl).mono ?_
  calc
    _ ≤ 2*b^2*m * (2*b) := mul_le_mul_of_nonneg_left (by
      linarith only [τ.bg, fee_le (K := ℂ)]) (by positivity)
    _ ≤ _ := by
      rw [show 2*b^2*m * (2*b) = (4*b^3)*m by ring, purse, pow_succ' b 3]
      have := τ.bpos
      gcongr; linarith only [τ.bg]


lemma len_k : t.len m t.depth * k ≤ purse b m := by
  have hl : t.len m t.depth ≤ b*m := (τ.budget (algebraMap qbar ℂ)).len m le_rfl
  refine (mul_le_mul hl τ.bk τ.kpos.le ((by positivity : (0:ℝ) ≤ _).trans hl)).trans ?_
  rw [mul_right_comm, ← pow_two]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ τ.b1 (by decide)) (by positivity)

lemma len : t.len m t.depth ≤ purse b m :=
  (le_mul_of_one_le_right (by positivity) τ.k1).trans τ.len_k

end Ticket

/-! ## Rank allowances -/

/-- Degree allowance. -/
abbrev deg (r : ℝ) (h : ℕ) := ⌈overhead r * h⌉₊

/-- Spill rank incurred through one sandwich. -/
def spill (t : Tape qbar) (r : ℝ) (h : ℕ) (D : ℝ) : ℝ :=
  (3 + 2*t.depth) * deg r h * D

namespace Ticket

variable (τ : Ticket B R r k b H q u t K ρ X N d L n m Y h)
include τ

lemma nde : (n:ℝ) * deg r h ≤ m/X := by
  rw [deg, ← τ.k_eq]
  exact τ.room.degree

lemma spill_cost {D : ℝ} (hD : 0 ≤ D) : q * spill t r h D ≤ m/X * D := by
  rw [spill, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ τ.nde) hD
  rw [τ.n_eq]; push_cast
  gcongr <;> linarith


lemma rank_budget {D : ℝ} (hD : 0 ≤ D) : 2 * (m/X * D) ≤ ρ*m*D := by
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (τ.rank_fraction m) hD

lemma rank {D : ℝ} (hD : 0 ≤ D) : q * spill t r h D ≤ ρ*m*D := by
  have := τ.Xpos
  exact (τ.spill_cost hD).trans ((le_mul_of_one_le_left (by positivity) (by norm_num)).trans
    (τ.rank_budget hD))

/-- Oversampling for a rank estimate on convolution. -/
lemma sample {D : ℝ} (hD : 0 ≤ D) :
    q * ((⌈20*(X*m)⌉₊ + m + 1) * (D/N)) ≤ m/X * D := by
  have hx := τ.Xpos
  have hl : (⌈20*(X*m)⌉₊:ℝ) + m + 1 ≤ 30 * (X*m) := by
    linarith only [τ.Xm, τ.m1, Nat.ceil_lt_add_one (show 0 ≤ 20 * (X*m) by positivity)]
  have hn := τ.Npos
  calc
    _ ≤ X * (30 * (X*m) * (D/N)) := by
      gcongr
      exact τ.qb.trans τ.bX
    _ = (30 * X^3 / N) * (m/X * D) := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hn).mpr (calc
      _ ≤ X * X^3 := by gcongr; linarith only [τ.Xg]
      _ ≤ N := by rw [← pow_succ', τ.Neq]; exact pow_le_pow_right₀ τ.X1 (by decide)))


lemma bridge_rank {D : ℝ} (hD : 0 ≤ D) :
    q * ((⌈20*(X*m)⌉₊ + m + 1) * (D/N) + (1 + 2*t.depth)*deg r h*D) + deg r h*D ≤
      ρ*m*D := by
  refine le_trans ?_ (τ.rank_budget hD)
  rw [mul_add, add_assoc, two_mul (m/X * D)]
  refine add_le_add (τ.sample hD) ?_
  rw [← mul_assoc, ← mul_assoc, ← add_mul, ← add_one_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ τ.nde) hD
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [τ.n_eq]; push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) t.depth]

end Ticket

/-! ## Reading out localization -/

open Matrix
open scoped Matrix.Norms.Operator Kronecker

open scoped Polynomial
open Path.Homotopic.Quotient

variable {P : Packet B.poles r Y h} {x : B.plane} {p : πpath B.anchor x}
variable {I : Type} [Fintype I] [DecidableEq I]
variable {s s' : Stage B I} {W : GL I ℂ} {Q : Matrix I I ℂ[X]}

namespace Ticket
variable (τ : Ticket B R r k b H q u t K ρ X N d L n m Y h)
include τ

/-- The room length is enough to label terms in the expansions. -/
theorem label (hp : Short r n p) {j} (hj : j ∈ (P.w B.anchor x).support) :
    Short r (pathLen k Y n) (j.trans p.symm) :=
  ((P.short hj).trans hp.symm).mono_length (by rw [τ.k_eq]; unfold pathLen; omega)

theorem label_quick (hp : Short r n p) {j} (hj : j ∈ (P.w B.anchor x).support) :
    Quick N (j.trans p.symm) :=
  τ.quick ((τ.label hp hj).mono_length ((Nat.le_add_right ..).trans τ.room.length))

lemma room' : Room (overhead r) X Y n m h := τ.k_eq ▸ τ.room

theorem hull {S : Set (Matrix I I ℂ)}
    (mat : Matched P n s s' W Q) (hp : Short r n p)
    (hs : ∀ w, Short r (pathLen k Y n) w → ratio s s' W w ∈ S) :
    HullApprox S m (4 * X * m) (flatten s s' W p (ev Q x)) :=
  ((mat.match_ hp).approx τ.room'.one_le_D τ.room'.Ylarge τ.room'.hlarge
    (fun _ hj => hs _ (τ.label hp hj))).mono τ.room'.cost τ.room'.prec


open scoped Pointwise in
theorem inverse {S : Set (Matrix I I ℂ)} (vs : s.Valid) (vs' : s'.Valid)
    (mat : Matched P n s s' W Q)
    (hs : ∀ w, Short r (pathLen k Y n) w → ratio s s' W w ∈ S)
    {z : ℂ} (hz : z ∈ closedBall (B.a:ℂ) (exp (-k))) :
    let w := flatten s s' W (direct B.anchor (toU _ z)) (ev Q z)
    IsUnit w ∧ HullApprox (S ^ ⌈Y⌉₊) m (4 * X * m) w⁻¹ := by
  obtain ⟨e, sh, dist⟩ := τ.anchor_reach hz
  have hp := sh.mono_length τ.n1
  obtain ⟨u,inv⟩ := (mat.match_ hp).approx_inv τ.room'.one_le_D τ.room'.Ylarge τ.room'.hlarge
    (fun _ hj => hs _ (τ.label hp hj)) hp.source hp.target dist opNorm_one_le
    (by rw [trans_symm, ratio_refl vs vs'])
  rw [e] at u inv
  rw [← nonsing_inv_eq_ringInverse] at inv
  exact ⟨u, inv.mono τ.room'.cost τ.room'.prec⟩

theorem flat_paid (mat : Matched P n s s' W Q) (hp : Short r n p) :
    Paid m (flatten s s' W p (ev Q x)) :=
  Paid.of_op (τ.hull (S := Set.univ) mat hp (by simp)).norm_le

end Ticket
end OAI.NumberTheory.Transcendence.MumfordTate.L.Jet
