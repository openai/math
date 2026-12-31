module

public import OAI.NumberTheory.Langlands.AR.Determinant
public import OAI.NumberTheory.Langlands.AR.Stationary
public import OAI.NumberTheory.Langlands.Win.WinSlice

/-!
# Rational intervals

An interval (segment) in a row with both endpoint degrees finite has an induced
degree and specializations of cuts. We specify it by
* the row;
* the generic object and how it is exhibited as a subquotient;
* likewise for the windows.

We also keep the possibility of choosing definally equal data (degree, specialization,
clocks) on the whole segment. The redundant parameters are to help work with
definitional equalities through changes of system.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

/-- Policy for interval endpoint degrees. -/
inductive Policy
  /-- Any finite. -/
  | all
  /-- Lower endpoint neutral. -/
  | base
  /-- Both endpoints neutral. -/
  | zero

namespace Policy

/-- Constraints on endpoint degrees. -/
structure Allows (p : Policy) (a b : EReal) : Prop where
  lo : a ≠ ⊥
  hi : b ≠ ⊥
  lo_zero : p ≠ .all → a = 0
  hi_zero : p = .zero → b = 0

variable {p : Policy} {a b : EReal}

theorem allows_all (ha : a ≠ ⊥) (hb : b ≠ ⊥) : all.Allows a b where
  lo := ha
  hi := hb
  lo_zero h := (h rfl).elim
  hi_zero := by simp

theorem allows_base (ha : a = 0) (hb : b ≠ ⊥) : base.Allows a b where
  lo := by simp [ha]
  hi := hb
  lo_zero _ := ha
  hi_zero := by simp

theorem allows_zero (p : Policy) (ha : a = 0) (hb : b = 0) : p.Allows a b where
  lo := by simp [ha]
  hi := by simp [hb]
  lo_zero _ := ha
  hi_zero _ := hb

theorem Allows.add {a' b' : EReal} (h : p.Allows a b) (h' : p.Allows a' b') :
    p.Allows (a+a') (b+b') where
  lo := EReal.add_ne_bot_iff.mpr ⟨h.lo, h'.lo⟩
  hi := EReal.add_ne_bot_iff.mpr ⟨h.hi, h'.hi⟩
  lo_zero hp := by rw [h.lo_zero hp, h'.lo_zero hp, add_zero]
  hi_zero hp := by rw [h.hi_zero hp, h'.hi_zero hp, add_zero]

end Policy

variable {I : Type} {n : I → ℝ} (R : AR n)

/-- Rational interval with specified presentations. -/
structure Segment (p : Policy) where
  x : R.C
  g : R.G
  q : Sq (R.gen x) g
  ok : p.Allows (R.d x q.lo) (R.d x q.hi)
  w : ∀ v, Win (R.L v)
  slice : ∀ v, Win.Slice (R.win v x) (w v)
  lo : ∀ v a b, ((slice v).seg a b).lo = R.sp v q.lo a b
  hi : ∀ v a b, ((slice v).seg a b).hi = R.sp v q.hi a b
  d : Sb g → EReal
  d_eq : ∀ U, d U = R.d x (q.pull U) - R.d x q.lo
  sp : ∀ v, Sb g → ∀ a b, Sb (w v a b)
  pull_sp : ∀ v U a b, ((slice v).seg a b).pull (sp v U a b) = R.sp v (q.pull U) a b
  clock : R.Stationary → ∀ v, Win.Clock (w v)
  pull_move : ∀ S v t {a b} (U : Sb (w v a b)),
    ((slice v).seg _ _).pull ((clock S v).move t U) =
      (S.clock v x).move t (((slice v).seg _ _).pull U)

namespace Segment

variable {R} {p : Policy} {x : R.C} {g : R.G}

/-- Constructor given a generic and window presentation. -/
@[instance_reducible]
def make (q : Sq (R.gen x) g) (ok : p.Allows (R.d x q.lo) (R.d x q.hi))
    {w : ∀ v, Win (R.L v)} (slice : ∀ v, Win.Slice (R.win v x) (w v))
    (lo : ∀ v a b, ((slice v).seg a b).lo = R.sp v q.lo a b)
    (hi : ∀ v a b, ((slice v).seg a b).hi = R.sp v q.hi a b) :
    R.Segment p := by
  have hclock (S : R.Stationary) (v : I) := (slice v).exists_clock (S.clock v x)
    (fun t a b => by rw [lo, lo, S.move_sp])
    (fun t a b => by rw [hi, hi, S.move_sp])
  exact {
    x := x
    g := g
    q := q
    ok := ok
    w := w
    slice := slice
    lo := lo
    hi := hi
    d U := R.d x (q.pull U) - R.d x q.lo
    d_eq _ := rfl
    sp v U a b := ((slice v).seg a b).push (R.sp v (q.pull U) a b)
    pull_sp v U a b := ((slice v).seg a b).pull_push_of_mem
      ((lo ..).le.trans (R.sp_mono v (q.lo_le_pull U) a b))
      ((R.sp_mono v (q.pull_le_hi U) a b).trans (hi ..).ge)
    clock S v := (hclock S v).choose
    pull_move S v := (hclock S v).choose_spec
  }

/-- Constructor given a generic presentation. -/
@[instance_reducible]
def ofSq (q : Sq (R.gen x) g) (ok : p.Allows (R.d x q.lo) (R.d x q.hi)) :
    R.Segment p :=
  let h (v : I) := Win.Slice.exists_interval
    (R.sp_strict v q.lo).isSub (R.sp_strict v q.hi).isSub (R.sp_mono v q.lo_le_hi)
  make q ok (fun v => (h v).choose_spec.choose)
    (fun v a b => congrFun (congrFun (h v).choose_spec.choose_spec.1 a) b)
    (fun v a b => congrFun (congrFun (h v).choose_spec.choose_spec.2 a) b)

/-- Standard segment. -/
@[instance_reducible]
def interval (l h : Sb (R.gen x)) (he : l ≤ h)
    (ok : p.Allows (R.d x l) (R.d x h)) : R.Segment p :=
  ofSq (Sq.interval l h) (by simpa only [Sq.interval_lo he, Sq.interval_hi] using ok)

/-- The whole row as a segment. -/
@[instance_reducible]
def whole (p : Policy) (x : R.C) (hx : p = .zero → R.d x ⊤ = 0) : R.Segment p where
  x := x
  g := R.gen x
  q := .refl _
  ok := by
    rw [Sq.refl_lo, Sq.refl_hi, R.d_bot]
    exact ⟨by simp, R.d_top_ne_bot _, fun _ => rfl, hx⟩
  w v := R.win v x
  slice v := .refl _
  lo v a b := by
    change (Sq.refl _).lo = _
    rw [Sq.refl_lo, Sq.refl_lo, R.sp_bot]
  hi v a b := by
    change (Sq.refl _).hi = _
    rw [Sq.refl_hi, Sq.refl_hi, R.sp_top]
  d := R.d x
  d_eq := by simp
  sp v := R.sp v
  pull_sp v U a b := by
    change (Sq.refl _).pull _ = _
    rw [Sq.refl_pull, Sq.refl_pull]
  clock S v := S.clock v x
  pull_move S v t _ _ U := by simp [Win.Slice.refl]

end Segment
end OAI.NumberTheory.Langlands.AR

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac
open bip

variable {C D : Ac} [Abel D] (F : AF C D)
  {x y : C} {a b : D}
  (q : Sq (F x) a) (r : Sq (F y) b)

/-- Product of relations on sum-wires. -/
def prodSq : Sq (F (bip x y)) (bip a b) :=
  (Sq.epi (F.bipIso x y).hom (F.bipIso x y).hom_epic).seq (q.prod r)

theorem prodSq_pull (U : Sb a) (V : Sb b) :
    (F.prodSq q r).pull (U.prod V) = F.prodSb (q.pull U) (r.pull V) := by
  rw [prodSq, Sq.seq_pull, Sq.epi_pull, Sq.prod_pull, prodSb_eq, IsoA.pull_eq_push]

theorem prodSq_lo : (F.prodSq q r).lo = F.prodSb q.lo r.lo := by
  rw [prodSq, Sq.seq_lo, Sq.epi_pull, Sq.prod_lo, prodSb_eq, IsoA.pull_eq_push]

theorem prodSq_hi : (F.prodSq q r).hi = F.prodSb q.hi r.hi := by
  rw [prodSq, Sq.seq_hi, Sq.epi_pull, Sq.prod_hi, prodSb_eq, IsoA.pull_eq_push]

theorem prodSq_has u v :
    (F.prodSq q r).has u v ↔ q.has (F.map fst u) (fst.act v) ∧ r.has (F.map snd u) (snd.act v) := by
  simp only [prodSq, Sq.seq_has, Sq.epi_has, Sq.prod_has, exists_eq_left']
  rw [← Mor.seq_apply, ← Mor.seq_apply _ snd, F.bipIso_hom_fst, F.bipIso_hom_snd]

theorem prodSq_fst : (F.prodSq q r).Square q (F.map fst) fst :=
  fun _ _ h => ((F.prodSq_has ..).mp h).1

theorem prodSq_snd : (F.prodSq q r).Square r (F.map snd) snd :=
  fun _ _ h => ((F.prodSq_has ..).mp h).2

theorem prodSq_inl : q.Square (F.prodSq q r) (F.map inl) inl := by
  intro u v h
  rw [prodSq_has, ← pair_zero_right]
  simp [h, r.has_zero]

theorem prodSq_inr : r.Square (F.prodSq q r) (F.map inr) inr := by
  intro u v h
  rw [prodSq_has, ← pair_zero_left]
  simp [h, q.has_zero]

end OAI.NumberTheory.Langlands.AF

namespace OAI.NumberTheory.Langlands.AR.Segment

variable {I : Type} {n : I → ℝ} {R : AR n} {p : Policy}
  (s t : R.Segment p)

/-- Sum of segments. -/
@[instance_reducible]
def plus : R.Segment p :=
  make (R.gen.prodSq s.q t.q)
    (by rw [AF.prodSq_lo, AF.prodSq_hi, d_prodSb, d_prodSb]; exact s.ok.add t.ok)
    (fun v => (Win.Slice.ofIso ((R.win v).bipIso s.x t.x)).seq
      ((s.slice v).prod (t.slice v)))
    (fun v a b => by
      change ((R.winAt v a b).prodSq ((s.slice v).seg a b) ((t.slice v).seg a b)).lo = _
      rw [AF.prodSq_lo, s.lo, t.lo, AF.prodSq_lo, sp_prodSb])
    (fun v a b => by
      change ((R.winAt v a b).prodSq ((s.slice v).seg a b) ((t.slice v).seg a b)).hi = _
      rw [AF.prodSq_hi, s.hi, t.hi, AF.prodSq_hi, sp_prodSb])

theorem plus_q : (s.plus t).q = R.gen.prodSq s.q t.q := rfl

theorem plus_seg (v : I) (a b : ℝ) :
    ((s.plus t).slice v).seg a b =
      (R.winAt v a b).prodSq ((s.slice v).seg a b) ((t.slice v).seg a b) := rfl

theorem plus_d (U : Sb s.g) (V : Sb t.g) :
    (s.plus t).d (U.prod V) = s.d U + t.d V := by
  rw [d_eq, d_eq s, d_eq t]
  change R.d (bip s.x t.x) ((R.gen.prodSq s.q t.q).pull _) -
    R.d (bip s.x t.x) (R.gen.prodSq s.q t.q).lo = _
  rw [AF.prodSq_pull, AF.prodSq_lo, d_prodSb, d_prodSb]
  exact EReal.add_sub_add_comm (.inl s.ok.lo) (.inr t.ok.lo)

def fee : ℝ := (R.d s.x s.q.lo).toReal

theorem coe_fee : (s.fee : EReal) = R.d s.x s.q.lo :=
  EReal.coe_toReal (R.d_ne_top _ _) s.ok.lo

theorem d_add_fee (U : Sb s.g) : s.d U + s.fee = R.d s.x (s.q.pull U) := by
  rw [d_eq, ← s.coe_fee, EReal.sub_add_cancel]

theorem d_bdd : ∃ r : ℝ, ∀ U, s.d U ≤ r := by
  obtain ⟨r, hr⟩ := R.d_bdd s.x
  refine ⟨r - s.fee, fun U => ?_⟩
  rw [d_eq, EReal.coe_sub, s.coe_fee]
  exact EReal.sub_le_sub (hr _) le_rfl

theorem d_bot : s.d ⊥ = 0 := by
  rw [d_eq, Sq.pull_bot, ← s.coe_fee, ← EReal.coe_sub, sub_self, EReal.coe_zero]

theorem d_top_ne_bot : s.d ⊤ ≠ ⊥ :=
  (EReal.add_ne_bot_iff.mp ((s.d_add_fee ⊤).trans_ne s.ok.hi)).1

theorem d_usc (U : Sb s.g) (r : ℝ) (h : s.d U < r) :
    ∃ ε > 0, ∀ V, (len R.G).sbDist U V < ε → s.d V < r := by
  have h' := EReal.add_lt_add_right_coe h s.fee
  rw [d_add_fee, ← EReal.coe_add] at h'
  obtain ⟨ε, hε, he⟩ := R.d_usc s.x _ _ h'
  refine ⟨ε, hε, fun V hV => ?_⟩
  rw [s.d_eq V, ← s.coe_fee]
  apply EReal.sub_lt_of_lt_add
  rw [← EReal.coe_add]
  apply he
  rwa [← Sb.dist_eq, Sq.dist_pull, Sb.dist_eq]

variable (v : I)

theorem low : Win.Strict _ (s.slice v).lo (rk s.q.lo) := by
  have : (s.slice v).lo = R.sp v s.q.lo := funext fun a => funext (s.lo v a)
  rw [this]
  exact R.sp_strict ..

theorem high : Win.Strict _ (s.slice v).hi (rk s.q.hi) := by
  have : (s.slice v).hi = R.sp v s.q.hi := funext fun a => funext (s.hi v a)
  rw [this]
  exact R.sp_strict ..

theorem law : Win.Law (s.w v) (len R.G s.g) := by
  rw [s.q.len_eq]
  exact (s.slice v).law (R.win_law v s.x).toExact (s.low v) (s.high v)

theorem sp_strict (U : Sb s.g) : Win.Strict (s.w v) (s.sp v U) (rk U) := by
  have hr : rk U = rk (s.q.pull U) - rk s.q.lo := by
    rw [Sq.rk_pull, add_sub_cancel_right]
  rw [hr]
  exact (s.slice v).strict (s.low v) (s.pull_sp v U) (R.sp_strict ..)

theorem move_sp (S : R.Stationary) (U : Sb s.g) (t a b : ℝ) :
    (s.clock S v).move t (s.sp v U a b) = s.sp v U (a+t) (b+t) := by
  apply ((s.slice v).seg _ _).pull_injective
  rw [s.pull_move, s.pull_sp, S.move_sp, s.pull_sp]

theorem defect (U V : Sb s.g) (a b : ℝ) :
    rk (s.sp v U a b ⊓ s.sp v V a b) - rk (s.sp v (U ⊓ V) a b) =
      R.defect v (s.q.pull U) (s.q.pull V) a b := by
  rw [R.defect_eq, ← Sq.pull_inf, ← s.pull_sp, ← s.pull_sp, ← s.pull_sp,
    ← Sq.pull_inf, Sq.rk_pull, Sq.rk_pull, add_sub_add_right_eq_sub]

theorem angle (U V : Sb s.g) (p : Finset I) (a b : I → ℝ) :
    s.d U + s.d V + ((∑ v ∈ p, n v *
      (rk (s.sp v U (a v) (b v) ⊓ s.sp v V (a v) (b v)) -
        rk (s.sp v (U ⊓ V) (a v) (b v)))) : ℝ)
    ≤ s.d (U ⊔ V) + s.d (U ⊓ V) := by
  have add (A B : Sb s.g) : s.d A + s.d B + ((s.fee + s.fee) : ℝ) =
      R.d s.x (s.q.pull A) + R.d s.x (s.q.pull B) := by
    rw [EReal.coe_add, add_add_add_comm, d_add_fee, d_add_fee]
  simp only [s.defect]
  rw [← (EReal.addLECancellable_coe (s.fee+s.fee)).add_le_add_iff_right, add_right_comm,
    add, add, Sq.pull_sup, Sq.pull_inf]
  exact R.angle_defect ..

end OAI.NumberTheory.Langlands.AR.Segment
