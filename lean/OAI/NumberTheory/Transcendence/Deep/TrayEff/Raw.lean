module

public import OAI.NumberTheory.Transcendence.Deep.TrayEff.Basic

/-!
# Universal tray, Horn laws

We need a weakly initial object among trays with UData (and level L).
Here we record the structures and laws, in a form that compiles to
effective sets of Horn clauses. There are some Skolem functions (e.g.
`proj` witnessing existence of a shadow); this is why we ask only
weak initiality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.UnivTray

open Tray

structure Raw (R : Type) (P : PLRing.{0,0}) where
  A : Type
  [zero : Zero A]
  [one : One A]
  [add : Add A]
  [neg : Neg A]
  [mul : Mul A]
  deg : ℤ → A → Prop
  F : ℕ → A → Prop
  sign : A → A
  d : A → A
  pd : ℕ → A → A
  M : Type
  [mone : One M]
  [mmul : Mul M]
  α : M → A
  dlog : M → A
  scal : R → A
  x : P.A → A
  m : P.M → M
  -- Skolem functions
  proj : A → A
  inv : A → A
  logunit : A → M
  jump : P.M → P.M → M
  -- auxiliary
  nat : ℕ → A
  pow : A → ℕ → A
  conv : ℕ → ℕ → A → A → A

namespace Raw

attribute [instance] zero one add neg mul mone mmul

variable {R : Type} {P : PLRing.{0,0}}

@[mk_iff]
structure IsRing (X : Raw R P) : Prop where
  add_assoc (a b c : X.A) : a + b + c = a + (b + c)
  add_zero (a : X.A) : a + 0 = a
  zero_add (a : X.A) : 0 + a = a
  add_comm (a b : X.A) : a + b = b + a
  neg_add_cancel (a : X.A) : -a + a = 0
  mul_assoc (a b c : X.A) : a * b * c = a * (b * c)
  mul_one (a : X.A) : a * 1 = a
  one_mul (a : X.A) : 1 * a = a
  mul_zero (a : X.A) : a * 0 = 0
  zero_mul (a : X.A) : 0 * a = 0
  left_distrib (a b c : X.A) : a * (b + c) = a * b + a * c
  right_distrib (a b c : X.A) : (a + b) * c = a * c + b * c

@[mk_iff]
structure IsDG (X : Raw R P) : Prop where
  sign_zero : X.sign 0 = 0
  sign_one : X.sign 1 = 1
  sign_add (a b) : X.sign (a + b) = X.sign a + X.sign b
  sign_mul (a b) : X.sign (a * b) = X.sign a * X.sign b
  sign_sign (a) : X.sign (X.sign a) = a
  zero_deg (i) : X.deg i 0
  one_mem : X.deg 0 1
  add_deg {i a b} : X.deg i a → X.deg i b → X.deg i (a + b)
  neg_deg {i a} : X.deg i a → X.deg i (-a)
  mul_mem {i j a b} : X.deg i a → X.deg j b → X.deg (i + j) (a * b)
  sign_even {i a} : Even i → X.deg i a → X.sign a = a
  sign_odd {i a} : Odd i → X.deg i a → X.sign a = -a
  comm_even {i a} : Even i → X.deg i a → ∀ b, a * b = b * a
  comm_odd {i a} : Odd i → X.deg i a → ∀ b, a * b = X.sign b * a
  mul_self_odd {i a} : Odd i → X.deg i a → a * a = 0
  d_zero : X.d 0 = 0
  d_add (a b) : X.d (a + b) = X.d a + X.d b
  d_mem {i a} : X.deg i a → X.deg (i + 1) (X.d a)
  d_mul (a b) : X.d (a * b) = X.d a * b + X.sign a * X.d b
  d_sign (a) : X.d (X.sign a) = -X.sign (X.d a)
  d_d (a) : X.d (X.d a) = 0
  nonneg {i a} : i < 0 → X.deg i a → a = 0

@[mk_iff]
structure IsFiltered (X : Raw R P) : Prop where
  zero_F (i) : X.F i 0
  add_F {i a b} : X.F i a → X.F i b → X.F i (a + b)
  neg_F {i a} : X.F i a → X.F i (-a)
  mul_left {i} (a) {b} : X.F i b → X.F i (a * b)
  mul_right {i} (a) {b} : X.F i b → X.F i (b * a)
  sign_F {i a} : X.F i a → X.F i (X.sign a)
  d_F {i a} : X.F i a → X.F i (X.d a)
  F_zero (a) : X.F 0 a
  F_anti {i j a} : i ≤ j → X.F j a → X.F i a
  F_mul {i j a b} : X.F i a → X.F j b → X.F (i + j) (a * b)
  deg_F {i : ℕ} {a} : X.deg i a → X.F i a
  proj_deg (a) : X.deg 0 (X.proj a)
  proj_F (a) : X.F 1 (a + -X.proj a)
  inv_deg {a} : X.deg 0 a → X.F 1 a → X.deg 0 (X.inv a)
  inv_mul {a} : X.deg 0 a → X.F 1 a → (1 + a) * X.inv a = 1

@[mk_iff]
structure IsPD (X : Raw R P) : Prop where
  nat_zero : X.nat 0 = 0
  nat_succ (n) : X.nat (n + 1) = X.nat n + 1
  pow_zero (a) : X.pow a 0 = 1
  pow_succ (a n) : X.pow a (n + 1) = X.pow a n * a
  conv_zero (n a b) : X.conv n 0 a b = 0
  conv_succ (n k a b) :
    X.conv n (k + 1) a b = X.conv n k a b + X.pd k a * X.pd (n - k) b
  pd_deg (n) {a} : X.deg 0 a → X.deg 0 (X.pd n a)
  pd_F {i} (n) {a} : 1 ≤ i → X.deg 0 a → X.F i a → X.F (i * n) (X.pd n a)
  pd_mem {n a} : n ≠ 0 → X.deg 0 a → X.F 1 a → X.F 1 (X.pd n a)
  zero {a} : X.deg 0 a → X.F 1 a → X.pd 0 a = 1
  one {a} : X.deg 0 a → X.F 1 a → X.pd 1 a = a
  add {a b} (n) : X.deg 0 a → X.deg 0 b → X.F 1 a → X.F 1 b →
    X.pd n (a + b) = X.conv n (n + 1) a b
  mul {a b} (n) : X.deg 0 a → X.deg 0 b → X.F 1 b →
    X.pd n (a * b) = X.pow a n * X.pd n b
  mul_pd (m n) {a} : X.deg 0 a → X.F 1 a →
    X.pd m a * X.pd n a = X.nat ((m + n).choose m) * X.pd (m + n) a
  comp (m n) {a} : n ≠ 0 → X.deg 0 a → X.F 1 a →
    X.pd m (X.pd n a) = X.nat (m.uniformBell n) * X.pd (m * n) a
  chain (n) {a} : X.deg 0 a → X.F 1 a →
    X.d (X.pd (n + 1) a) = X.pd n a * X.d a

@[mk_iff]
structure IsLog (X : Raw R P) : Prop where
  mul_assoc (l m n : X.M) : l * m * n = l * (m * n)
  mul_comm (m n : X.M) : m * n = n * m
  mul_one (m : X.M) : m * 1 = m
  one_mul (m : X.M) : 1 * m = m
  cancel (l m n : X.M) : l * m = l * n → m = n
  α_deg (m) : X.deg 0 (X.α m)
  α_one : X.α 1 = 1
  α_mul (m n) : X.α (m * n) = X.α m * X.α n
  unit {a b} : X.deg 0 a → X.deg 0 b → a * b = 1 → X.α (X.logunit a) = a
  inj {a b} (m n) : X.deg 0 a → X.deg 0 b → a * b = 1 →
    X.α m = a → X.α n = a → m = n
  dlog_mem (m) : X.deg 1 (X.dlog m)
  d_dlog (m) : X.d (X.dlog m) = 0
  dlog_mul (m n) : X.dlog (m * n) = X.dlog m + X.dlog n
  d_α (m) : X.d (X.α m) = X.α m * X.dlog m

@[mk_iff]
structure IsUnder [CommRing R] (X : Raw R P) (f : R → P.A) : Prop where
  scal_deg (r) : X.deg 0 (X.scal r)
  d_scal (r) : X.d (X.scal r) = 0
  scal_zero : X.scal 0 = 0
  scal_one : X.scal 1 = 1
  scal_add (r s) : X.scal (r + s) = X.scal r + X.scal s
  scal_mul (r s) : X.scal (r * s) = X.scal r * X.scal s
  x_deg (a) : X.deg 0 (X.x a)
  x_zero : X.F 1 (X.x 0 + -0)
  x_one : X.F 1 (X.x 1 + -1)
  x_add (a b) : X.F 1 (X.x (a + b) + -(X.x a + X.x b))
  x_mul (a b) : X.F 1 (X.x (a * b) + -(X.x a * X.x b))
  m_α (p) : X.F 1 (X.α (X.m p) + -X.x (P.α p))
  jump_mul (p q) : X.m p * X.m q * X.jump p q = X.m (p * q)
  jump_α (p q) : X.F 1 (X.α (X.jump p q) + -1)
  comm (r) : X.F 1 (X.x (f r) + -X.scal r)

@[mk_iff]
structure Model [CommRing R] (X : Raw R P) (L : ℕ∞)
    (f : (basic R).res.Hom P) (flag : Bool) : Prop where
  ring : X.IsRing
  dg : X.IsDG
  filt : X.IsFiltered
  pd : X.IsPD
  log : X.IsLog
  under : X.IsUnder (fun r => f.ring (basicRing R r))
  level {i : ℕ} {a} : L ≤ i → X.F i a → a = 0
  J {a} : flag = true → X.deg 0 a → X.F 1 a → a = 0

structure Hom (X Y : Raw R P) where
  g : X.A → Y.A
  h : X.M → Y.M
  zero : g 0 = 0
  one : g 1 = 1
  add (a b) : g (a + b) = g a + g b
  mul (a b) : g (a * b) = g a * g b
  sign (a) : g (X.sign a) = Y.sign (g a)
  d (a) : g (X.d a) = Y.d (g a)
  pd (n a) : g (X.pd n a) = Y.pd n (g a)
  deg {i a} : X.deg i a → Y.deg i (g a)
  F {i a} : X.F i a → Y.F i (g a)
  mone : h 1 = 1
  mmul (m n) : h (m * n) = h m * h n
  α (m) : g (X.α m) = Y.α (h m)
  dlog (m) : g (X.dlog m) = Y.dlog (h m)
  scal (r) : g (X.scal r) = Y.scal r
  x (a) : g (X.x a) = Y.x a
  m (p) : h (X.m p) = Y.m p

/-! ## Decoding -/

namespace Model
variable [CommRing R] {X : Raw R P} {L : ℕ∞} {f : (basic R).res.Hom P} {flag : Bool}
    (s : X.Model L f flag)
include s

abbrev ringA : Ring X.A where
  __ := s.ring
  nsmul := nsmulRec
  zsmul := zsmulRec

@[implicit_reducible] def cdga : CDGA :=
  letI := s.ringA
  { carrier := X.A
    deg i := {
      carrier := {a | X.deg i a}
      zero_mem' := s.dg.zero_deg i
      add_mem' := s.dg.add_deg
      neg_mem' := s.dg.neg_deg }
    sign := {
      toFun := X.sign
      map_zero' := s.dg.sign_zero
      map_one' := s.dg.sign_one
      map_add' := s.dg.sign_add
      map_mul' := s.dg.sign_mul }
    d := { toFun := X.d, map_zero' := s.dg.d_zero, map_add' := s.dg.d_add }
    __ := s.dg }

abbrev F (i : ℕ) : s.cdga.DGIdeal where
  carrier := {a | X.F i a}
  zero_mem' := s.filt.zero_F i
  add_mem' := s.filt.add_F
  neg_mem' := s.filt.neg_F
  mul_mem_left' := s.filt.mul_left
  mul_mem_right' := s.filt.mul_right
  sign_mem' := s.filt.sign_F
  d_mem' := s.filt.d_F

open Classical in
def γ (n : ℕ) (a : s.cdga.deg0) : s.cdga.deg0 :=
  if a ∈ (s.F 1).deg0 then ⟨X.pd n a.val, s.pd.pd_deg n a.property⟩ else 0

lemma val_γ (n : ℕ) {a : s.cdga.deg0} (ha : a ∈ (s.F 1).deg0) :
    (s.γ n a).val = X.pd n a.val := by rw [γ, ite_eq_left ha]

lemma γ_mem {n : ℕ} {a : s.cdga.deg0} (hn : n ≠ 0) (ha : a ∈ (s.F 1).deg0) :
    s.γ n a ∈ (s.F 1).deg0 := by
  rw [γ, ite_eq_left ha]
  exact s.pd.pd_mem hn a.property ha

lemma nat (n : ℕ) : (n : s.cdga) = X.nat n := by
  induction n with
  | zero => rw [Nat.cast_zero, s.pd.nat_zero]
  | succ n ih => rw [Nat.cast_succ, ih, s.pd.nat_succ]

lemma pow (a : s.cdga) (n : ℕ) : a ^ n = X.pow a n := by
  induction n with
  | zero => rw [pow_zero, s.pd.pow_zero]
  | succ n ih => rw [pow_succ, ih, s.pd.pow_succ]

lemma conv (n k : ℕ) {a b} (ha : a ∈ (s.F 1).deg0) (hb : b ∈ (s.F 1).deg0) :
    (∑ i ∈ Finset.range k, s.γ i a * s.γ (n - i) b).val = X.conv n k a.val b.val := by
  induction k with
  | zero => rw [Finset.sum_range_zero, s.pd.conv_zero]; rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, GA.Piece.val_add, ih, GA.Piece.val_mul,
      s.val_γ _ ha, s.val_γ _ hb, s.pd.conv_succ]

abbrev div : DividedPowers (s.F 1).deg0 where
  dpow := s.γ
  dpow_null ha := ite_eq_right ha
  dpow_mem := s.γ_mem
  dpow_zero {a} ha := GA.Piece.ext ((s.val_γ 0 ha).trans (s.pd.zero a.property ha))
  dpow_one {a} ha := GA.Piece.ext ((s.val_γ 1 ha).trans (s.pd.one a.property ha))
  dpow_add {n a b} ha hb := by
    apply GA.Piece.ext
    rw [s.val_γ _ (add_mem ha hb), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      s.conv _ _ ha hb]
    exact s.pd.add _ a.property b.property ha hb
  dpow_mul {n a b} hb := by
    apply GA.Piece.ext
    rw [s.val_γ _ (Ideal.mul_mem_left _ a hb), GA.Piece.val_mul, GA.Piece.val_mul,
      GA.Piece.val_pow,
      s.pow, s.val_γ _ hb]
    exact s.pd.mul _ a.property b.property hb
  mul_dpow {m n a} ha := by
    apply GA.Piece.ext
    simp only [GA.Piece.val_mul, GA.Piece.val_natCast, s.nat, s.val_γ _ ha]
    exact s.pd.mul_pd _ _ a.property ha
  dpow_comp {m n a} hn ha := by
    apply GA.Piece.ext
    rw [s.val_γ _ (s.γ_mem hn ha), s.val_γ _ ha, GA.Piece.val_mul, GA.Piece.val_natCast,
      s.nat, s.val_γ _ ha]
    exact s.pd.comp _ _ hn a.property ha

@[implicit_reducible] def frame : Frame where
  toCDGA := s.cdga
  nonneg _ hi := le_bot_iff.mp fun _ => s.dg.nonneg hi
  F := s.F
  F_zero := top_unique fun _ _ => s.filt.F_zero _
  F_anti _ _ h _ := s.filt.F_anti h
  F_mul := s.filt.F_mul
  deg_F := s.filt.deg_F
  shadow a := ⟨⟨X.proj a, s.filt.proj_deg a⟩, s.filt.proj_F a⟩
  pd := s.div
  F_dpow {i a} n hi ha := by
    have k : a ∈ (s.F 1).deg0 := s.filt.F_anti hi ha
    change s.γ _ _ ∈ _
    rw [γ, ite_eq_left k]
    exact s.pd.pd_F n hi a.property ha
  d_dpow n a ha := by
    change s.cdga.d (s.γ _ _).val = (s.γ _ _).val * _
    rw [s.val_γ _ ha, s.val_γ _ ha]
    exact s.pd.chain n a.property ha

abbrev prelog : Prelog s.frame.deg0 :=
  letI : CommMonoid X.M := { __ := s.log }
  ⟨X.M, {
    toFun m := ⟨_, s.log.α_deg m⟩
    map_one' := GA.Piece.ext s.log.α_one
    map_mul' m n := GA.Piece.ext (s.log.α_mul m n) }⟩

lemma logunit (u : s.frame.deg0ˣ) : s.prelog.α (X.logunit u.val.val) = u.val :=
  GA.Piece.ext (s.log.unit u.val.property u.inv.property
    (congrArg GA.Piece.val u.val_inv))

@[implicit_reducible] def tray : Tray where
  toFrame := s.frame
  unitOK {a} ha := IsUnit.of_mul_eq_one
    ⟨X.inv a.val, s.filt.inv_deg a.property ha⟩
    (GA.Piece.ext (s.filt.inv_mul a.property ha))
  log := s.prelog
  isLog u := ⟨_, s.logunit u, fun _ h =>
    s.log.inj _ _ u.val.property u.inv.property
      (congrArg GA.Piece.val u.val_inv)
      (congrArg GA.Piece.val h)
      (congrArg GA.Piece.val (s.logunit u))⟩
  cancel := {
    mul_left_cancel l _ _ := s.log.cancel l _ _
    mul_right_cancel l m n h := s.log.cancel l m n
      ((s.log.mul_comm _ _).trans (h.trans (s.log.mul_comm _ _))) }
  dlog := X.dlog
  __ := s.log

lemma atLevel : s.tray.At L :=
  fun _ hi => le_bot_iff.mp fun _ => s.level hi

lemma botJ (h : flag = true) : s.tray.J = ⊥ :=
  le_bot_iff.mp (fun a ha => Ideal.mem_bot.mpr (GA.Piece.ext (s.J h a.property ha)))

abbrev base : (basic R).Hom s.tray := basicLift
  { toFun r := ⟨_, s.under.scal_deg r⟩
    map_zero' := GA.Piece.ext s.under.scal_zero
    map_one' := GA.Piece.ext s.under.scal_one
    map_add' r t := GA.Piece.ext (s.under.scal_add r t)
    map_mul' r t := GA.Piece.ext (s.under.scal_mul r t) }
  s.under.d_scal

lemma red_jump (p q) : s.tray.redM (X.jump p q) = 1 := by
  symm
  refine s.tray.res_isLog.inj (by simp) ?_
  rw [map_one, s.tray.red.comm, ← map_one s.tray.red0]
  exact (s.tray.red_eq.mpr (s.under.jump_α p q)).symm

lemma red_mul (p q) :
    s.tray.redM (X.m (p * q)) = s.tray.redM (X.m p) * s.tray.redM (X.m q) := by
  rw [← s.under.jump_mul, map_mul, map_mul, s.red_jump, mul_one]

abbrev x (a : P.A) : s.tray.deg0 := ⟨_, s.under.x_deg a⟩

abbrev residue : P.Hom s.tray.res where
  ring := {
    toFun a := s.tray.red0 (s.x a)
    map_zero' := by
      rw [← map_zero s.tray.red0]
      exact s.tray.red_eq.mpr s.under.x_zero
    map_one' := by
      rw [← map_one s.tray.red0]
      exact s.tray.red_eq.mpr s.under.x_one
    map_add' a b := by
      rw [← map_add]
      exact s.tray.red_eq.mpr (s.under.x_add a b)
    map_mul' a b := by
      rw [← map_mul]
      exact s.tray.red_eq.mpr (s.under.x_mul a b) }
  log := {
    map := {
      toFun p := s.tray.redM (X.m p)
      map_mul' := s.red_mul
      map_one' := by
        refine mul_left_cancel (a := s.tray.redM (X.m 1)) ?_
        rw [mul_one, ← s.red_mul, mul_one] }
    comm p := (s.tray.red.comm (X.m p)).trans (s.tray.red_eq.mpr (s.under.m_α p)) }

@[implicit_reducible] def data : UData f s.tray where
  base := s.base
  residue := s.residue
  comm := by
    refine basicRes_ext s.tray.res_isLog fun r => ?_
    rw [← red_basicEquiv, s.base.res_red_ring]
    exact s.tray.red_eq.mpr (s.under.comm r)
  x := s.x
  m := X.m
  red_x _ := rfl
  red_m _ := rfl

end Model

/-! ## Expansion -/

namespace Expand

section
variable {T : Tray.{0}}

open Classical in
def deg0 (a : T) : T.deg0 :=
  if h : a ∈ T.deg 0 then ⟨a, h⟩ else 0

lemma deg0_val {a : T} (ha : a ∈ T.deg 0) : deg0 a = ⟨a, ha⟩ :=
  dite_eq_left ha

def γ (n : ℕ) (a : T) : T :=
  T.pd n (deg0 a)

@[simp] lemma γ_val (n) (a : T.deg0) :
    γ n (a : T) = T.pd n a := by rw [γ, deg0_val a.property]

def inv (a : T) : T.deg0 := Ring.inverse (1 + deg0 a)

open Classical in
def logunit (a : T) : T.log.M :=
  if h : IsUnit (deg0 a) then T.isLog.unit h.unit else 1

end

variable [CommRing R] {L : ℕ∞} {f : (basic R).res.Hom P} {flag : Bool}
    {T : Tray.{0}} (d : UData f T)

lemma congr (p q) : T.redM (d.m (p * q)) = T.redM (d.m p * d.m q) := by simp

abbrev raw : Raw R P where
  A := T
  M := T.log.M
  deg i a := a ∈ T.deg i
  F i a := a ∈ T.F i
  sign := T.sign
  d := T.d
  pd := γ
  α m := T.log.α m
  dlog := T.dlog
  scal r := d.base.f r
  x a := d.x a
  m := d.m
  proj a := (T.shadow a).choose
  inv a := inv a
  logunit := logunit
  jump p q := T.twist (T.ratio (congr d p q))
  nat n := n
  pow a n := a ^ n
  conv n k a b := ∑ i ∈ Finset.range k, γ i a * γ (n - i) b

lemma ring : (raw d).IsRing where
  __ := T.instRing

lemma dg : (raw d).IsDG where
  sign_zero := map_zero T.sign
  sign_one := map_one T.sign
  sign_add := map_add T.sign
  sign_mul := map_mul T.sign
  d_zero := map_zero T.d
  d_add := map_add T.d
  zero_deg i := zero_mem (T.deg i)
  add_deg := add_mem
  neg_deg := neg_mem
  nonneg := T.eq_zero_neg
  __ := T.toCDGA

lemma filt : (raw d).IsFiltered where
  zero_F i := zero_mem (T.F i)
  add_F := add_mem
  neg_F := neg_mem
  mul_left {i} a _ := (T.F i).mul_mem_left a
  mul_right {i} a _ := (T.F i).mul_mem_right a
  sign_F {i} := (T.F i).sign_mem
  d_F {i} := (T.F i).d_mem
  F_zero a := show a ∈ T.F 0 by simp
  F_anti h k := T.F_anti h k
  proj_deg a := (T.shadow a).choose.property
  proj_F a := by simpa only [sub_eq_add_neg] using (T.shadow a).choose_spec
  inv_deg {a} _ _ := (inv (a : T)).property
  inv_mul {a} ha h := by
    have k : 1 + (deg0 (a : T)).val = 1 + a := by rw [deg0_val ha]
    rw [← k]
    exact congrArg GA.Piece.val (Ring.mul_inverse_cancel _
      (T.unitOK (by rw [deg0_val ha]; exact h)))
  __ := T

omit [CommRing R] in
lemma pick {a : T} (h : a ∈ T.deg 0) : ∃ x : T.deg0, a = x :=
  ⟨⟨a, h⟩, rfl⟩

lemma pd : (raw d).IsPD := by
  rw [isPD_iff]
  dsimp only [raw]
  refine ⟨Nat.cast_zero, Nat.cast_succ, pow_zero, pow_succ,
    fun _ _ _ => Finset.sum_range_zero _, fun _ _ _ _ => Finset.sum_range_succ ..,
    fun n a _ => (T.pd n (deg0 a)).property,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i n a hi ha h
    obtain ⟨x, rfl⟩ := pick ha
    rw [γ_val]
    exact T.F_dpow n hi h
  · intro n a hn ha h
    obtain ⟨x, rfl⟩ := pick ha
    rw [γ_val]
    exact T.pd.dpow_mem hn h
  · intro a ha h
    obtain ⟨x, rfl⟩ := pick ha
    rw [γ_val, T.pd.dpow_zero h]; rfl
  · intro a ha h
    obtain ⟨x, rfl⟩ := pick ha
    rw [γ_val, T.pd.dpow_one h]
  · intro a b n ha hb h k
    obtain ⟨x, rfl⟩ := pick ha
    obtain ⟨y, rfl⟩ := pick hb
    rw [← GA.Piece.val_add, γ_val, T.pd.dpow_add h k,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp
  · intro a b n ha hb k
    obtain ⟨x, rfl⟩ := pick ha
    obtain ⟨y, rfl⟩ := pick hb
    rw [← GA.Piece.val_mul, γ_val, T.pd.dpow_mul k]
    simp
  · intro m n a ha h
    obtain ⟨x, rfl⟩ := pick ha
    rw [γ_val, γ_val, ← GA.Piece.val_mul, T.pd.mul_dpow h]
    simp
  · intro m n a hn ha h
    obtain ⟨x, rfl⟩ := pick ha
    rw [γ_val, γ_val, T.pd.dpow_comp hn h]
    simp
  · intro n a ha h
    obtain ⟨x, rfl⟩ := pick ha
    rw [γ_val, T.d_dpow n h, γ_val]
    rfl

lemma log : (raw d).IsLog where
  __ := T.log.monoid
  cancel _ _ _ := mul_left_cancel (G := T.log.M)
  α_deg m := (T.log.α m).property
  α_one := congrArg GA.Piece.val (map_one T.log.α)
  α_mul m n := congrArg GA.Piece.val (map_mul T.log.α m n)
  unit {a b} ha hb h := by
    dsimp only [raw] at *
    obtain ⟨x, rfl⟩ := pick ha
    have k : IsUnit (deg0 (x : T)) := IsUnit.of_mul_eq_one ⟨b, hb⟩
      (by rw [deg0_val ha]; exact GA.Piece.ext h)
    rw [logunit, dite_eq_left k]
    simp [deg0_val]
  inj {a b} m n _ hb h u v :=
    T.isLog.inj (IsUnit.of_mul_eq_one ⟨b, hb⟩ (GA.Piece.ext
      ((congrArg (fun x : T => x * b) u).trans h))) (GA.Piece.ext (u.trans v.symm))
  __ := T

omit [CommRing R] in
lemma mem {x y : T.deg0} (h : T.red0 x = T.red0 y) :
    (x : T) + -(y : T) ∈ T.F 1 := by
  rw [← sub_eq_add_neg]
  exact T.red_eq.mp h

lemma under : (raw d).IsUnder (fun r => f.ring (basicRing R r)) where
  scal_deg r := (d.base.f0 (basicEquiv R r)).property
  d_scal r := (d.base.basicConstants r).property
  scal_zero := map_zero d.base.f
  scal_one := map_one d.base.f
  scal_add := map_add d.base.f
  scal_mul := map_mul d.base.f
  x_deg a := (d.x a).property
  x_zero := mem (x := d.x 0) (y := 0) (by simp)
  x_one := mem (x := d.x 1) (y := 1) (by simp)
  x_add a b := mem (x := d.x _) (y := d.x a + d.x b) (by simp)
  x_mul a b := mem (x := d.x _) (y := d.x a * d.x b) (by simp)
  m_α p := mem (x := T.log.α (d.m p)) (y := d.x _)
    (by rw [← T.red.comm, d.red_m, d.residue.comm, d.red_x])
  jump_mul p q := (T.ratio_spec (congr d p q)).symm
  jump_α p q := mem (x := T.log.α (T.twist (T.ratio (congr d p q)))) (y := 1)
    (by rw [← T.red.comm, T.red_twist, map_one, map_one])
  comm r := mem (x := d.x _) (y := d.base.f0 (basicEquiv R r))
    (by
      rw [d.red_x, ← d.base.res_red_ring]
      exact PLRing.Hom.congr_ring d.comm (basicRing R r))

lemma model (l : T.At L) (j : flag = true → T.J = ⊥) :
    (raw d).Model L f flag where
  ring := ring d
  dg := dg d
  filt := filt d
  pd := pd d
  log := log d
  under := under d
  level hi h := l.eq_zero hi h
  J {a} e ha h :=
    congrArg GA.Piece.val (Ideal.mem_bot.mp
      (show (⟨a, ha⟩ : T.deg0) ∈ (⊥ : Ideal _) from (j e).le h))

variable {X : Raw R P} (s : X.Model L f flag) (m : X.Hom (raw d))

abbrev cdgaHom : s.cdga.Hom T where
  f := {
    toFun := m.g
    map_zero' := m.zero
    map_one' := m.one
    map_add' := m.add
    map_mul' := m.mul }
  map_sign := m.sign
  map_mem := m.deg
  map_d := m.d

abbrev hom : s.tray.Hom T where
  toCDGA := cdgaHom d s m
  map_F := m.F
  map_dpow n a ha := by
    apply GA.Piece.ext
    rw [← γ_val]
    change m.g (s.γ n a).val = _
    rw [s.val_γ n ha]
    exact m.pd n _
  log := {
    map := {
      toFun := m.h
      map_one' := m.mone
      map_mul' := m.mmul }
    comm p := GA.Piece.ext (m.α p).symm }
  map_dlog := m.dlog

lemma data : s.data.map (hom d s m) = d :=
  UData.ext (basic_ext m.scal) (fun a => GA.Piece.ext (m.x a)) m.m

end Expand
end Raw
end OAI.NumberTheory.Transcendence.Effective.UnivTray
