module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Through
public import OAI.NumberTheory.Langlands.Refund

/-!
Stamp ideal comparisons via row detection.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG

namespace Clip

section
variable {k : Type} [CommRing k] {X : Space k} {G : GD X} {t : Parameter G}
  {u d : EStamp G}

lemma value_imprint (p : u.Vertical t) (A : ValEnv k) {x : X A.R}
    (hx : t.val x ≠ 0) :
    ∃ b : A.R, u.ideal.val x = Ideal.span {b} ∧ A.ι b ≠ 0 ∧
      VDivR.eval A x hx p.imprint = A.val (A.ι b) := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty u.L.val x
  refine ⟨_, u.stamp.val_frame e, p.extends_sec.coeff_ne A hx e.dual, ?_⟩
  exact (VDivR.eval_of ..).trans (p.extends_sec.height A hx e.dual)

private lemma anti (A : ValEnv k) {a b : A.R} (hb : A.ι b ≠ 0)
    (le : Ideal.span {b} ≤ Ideal.span {a}) : A.val (A.ι a) ≤ A.val (A.ι b) := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton] at le
  obtain ⟨c,rfl⟩ := le
  rw [A.ι_mul] at *
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hb
  rw [A.val_mul h1 h2]
  exact le_add_of_nonneg_right (A.val_nonneg h2)

lemma value_of_generator (p : u.Vertical t) (A : ValEnv k) {x : X A.R}
    (hx : t.val x ≠ 0) {a : A.R} (ha : u.ideal.val x = Ideal.span {a}) :
    a ≠ 0 ∧ VDivR.eval A x hx p.imprint = A.val (A.ι a) := by
  obtain ⟨b,hb,h,v⟩ := value_imprint p A hx
  rw [ha] at hb
  have nz : A.ι a ≠ 0 := by
    intro e
    apply h; rw [A.ι_eq_zero]
    have div := hb.ge
    rwa [A.ι_eq_zero.mp e, Ideal.span_singleton_le_iff_mem,
      Ideal.mem_span_singleton, zero_dvd_iff] at div
  rw [v]
  exact ⟨mt A.ι_eq_zero.mpr nz, le_antisymm (anti A nz hb.le) (anti A h hb.ge)⟩

variable (p : u.Vertical t) (q : d.Vertical t)

lemma touch_imprint_le (le : u.ideal ≤ d.ideal) (r : t.Touch) :
    r.eval q.imprint ≤ r.eval p.imprint := by
  obtain ⟨a,ha,na,va⟩ := value_imprint p r.A r.hx
  obtain ⟨b,hb,_,vb⟩ := value_imprint q r.A r.hx
  rw [Parameter.Touch.eval, va, vb]
  exact anti _ na (ha.ge.trans ((le _).trans hb.le))

lemma is_balanced (rows : t.Rows) (le : u.ideal ≤ d.ideal) :
    (p.imprint - q.imprint).Eff := by
  rw [EStamp.Vertical.imprint, EStamp.Vertical.imprint, ← map_sub]
  apply VDivR.eff_of
  apply rows.detect
  intro i
  rw [map_sub, sub_nonneg, ← Parameter.Touch.eval_of, ← Parameter.Touch.eval_of]
  exact touch_imprint_le p q le _

lemma remainder (rows : t.Rows) (good : t.Good)
    (h : (p.imprint - q.imprint).Eff) :
    ∃ e : EStamp G, (d.mul e).Same u := by
  have hr : (p.toVDiv - q.toVDiv).Effective := by
    apply rows.detect
    intro i
    rw [← Parameter.Touch.eval_of, map_sub (RealCoeff.of)]
    exact (rows.row i).eval_nonneg h.effective
  obtain ⟨e,v,hv⟩ := hr.stamp good
  refine ⟨e, ((q.mul v).eq_iff p good.toRegular).mp ?_⟩
  rw [q.toVDiv_mul v, hv, add_sub_cancel]

lemma balance_iff (rows : t.Rows) (good : t.Good) :
    (p.imprint - q.imprint).Eff ↔ u.ideal ≤ d.ideal := by
  refine ⟨fun h => ?_, is_balanced p q rows⟩
  obtain ⟨e,he⟩ := remainder p q rows good h
  rw [← he.ideal, EStamp.mul_ideal]
  intro _ _
  exact Ideal.mul_le_left

end

variable {R : Roster} {X : Space R.k} {G : GD X} {t : Parameter G} {u : EStamp G}
  {n : ℕ}

lemma Cap.vertical (c : Cap t u n) : u.Vertical t :=
  fun _ x hx => Ideal.eq_top_of_isUnit_mem _ (c x) (hx.pow _)

/-- Scalar fee n. -/
def ceilingParam (t : Parameter G) (n : ℕ) : Parameter G where
  val x := t.val x ^ n
  map f x := (map_pow f.hom _ _).trans (congrArg (· ^ n) (t.map f x))
  inv e := congrArg (· ^ n) (t.inv e)

def ceiling (t : Parameter G) (n : ℕ) : EStamp G where
  L := .one _
  e := (ceilingParam t n).sec_inv.hom

lemma ceiling_ideal (t : Parameter G) (n : ℕ) {B} (x : X B) :
    (ceiling t n).ideal.val x = Ideal.span {t.val x ^ n} := by
  refine ((ceiling t n).stamp.val_frame (QC.Line.Frame.one x)).trans ?_
  change Ideal.span {(1:B) * t.val x ^ n} = _
  rw [one_mul]

lemma ceiling_le : (ceiling t n).ideal ≤ u.ideal ↔ Cap t u n := by
  change (∀ {B} (x : X B), (ceiling t n).ideal.val x ≤ u.ideal.val x) ↔ _
  simp only [ceiling_ideal, Ideal.span_singleton_le_iff_mem, Cap]

lemma ceiling_cap (t : Parameter G) (n : ℕ) : Cap t (ceiling t n) n :=
  ceiling_le.mp le_rfl

lemma ceiling_imprint (rows : t.Rows) (good : t.Good) (n : ℕ) :
    (ceiling_cap t n).vertical.imprint = n • VDivR.scalar t := by
  apply rows.ext good
  intro i
  let r := rows.row i
  change r.eval _ = r.eval _
  rw [map_nsmul, Parameter.Touch.eval_scalar, Parameter.Touch.eval,
    (value_of_generator _ r.A r.hx (ceiling_ideal ..)).2]
  generalize n = m
  have hz : r.A.ι (t.val r.x) ≠ 0 := mt r.A.ι_eq_zero.mp r.hx
  have pow : r.A.ι (t.val r.x ^ m) = r.A.ι (t.val r.x) ^ m := map_pow r.A.ι.hom _ _
  rw [pow]; clear pow
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, r.A.val_mul (pow_ne_zero _ hz) hz, ih, r.norm, succ_nsmul]

end Clip

namespace Farm.Day

open Clip

variable {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O} {dim : ℕ}
  (h : M.Day dim)
  {u d : EStamp M.gd}

include h

lemma balance (p : u.Vertical M.param) (q : d.Vertical M.param) :
    (p.imprint - q.imprint).Eff ↔ u.ideal ≤ d.ideal :=
  balance_iff p q h.rows.some h.good

lemma cap_iff (p : u.Vertical M.param) (n : ℕ) :
    Cap M.param u n ↔ (n • VDivR.scalar M.param - p.imprint).Eff := by
  rw [← ceiling_imprint h.rows.some h.good, h.balance, ceiling_le]

end Farm.Day

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
