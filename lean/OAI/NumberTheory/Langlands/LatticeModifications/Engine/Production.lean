module

public import OAI.NumberTheory.Langlands.LatticeModifications.Engine.Studio.Invoice
public import OAI.NumberTheory.Langlands.LatticeModifications.Engine.Roster
import OAI.NumberTheory.Langlands.LatticeModifications.Engine.Padding
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Production and wage guarantee

Plan and installation, achieving all specified pricing bids and lifts on
safe sites.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Engine

open Rates Real Finset

variable {g : Bounds} {m : Micro} {w : Stock m} {Leg α J C : Type}
  {c : ClockData Leg} {tag : w.Leaf → α} {o : Orders c α J C}
variable [Fintype Leg] [Fintype J] [Fintype C] [DecidableEq C]
variable {u : ℝ} {h : Chassis c} {a : Roster g tag o}
open MeterTree

structure Production (a : Roster g tag o) (h : Chassis c) (u : ℝ) where
  v : o.Command h g.b
  hu : 0 < u
  hv : v.Proper g.p g.K g.B g.s u

private lemma rebill [GeoAPI] {pair run : Bool} {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Studio g pair run ι u) {X y} (good : S.Canvas X y)
    (v : Control g.b pair ι) (e : S.v = v)
    {t : ℝ} (ht : t ∈ Set.Icc 1 g.B) (r : v.Records) (h : v.Quote g.D g.K g.R run X t r) :
    |(Sheet.bill y S.coil.mat (t • temp S.base) - t * S.reading S.base) -
      exp (-S.z.root) * v.wage g.q run t r| ≤ exp (-S.z.root) * (u / g.B^4) := by
  subst v
  exact good.fee h ht

namespace Production

variable (p : Production a h u)

abbrev S (b : a.Packet) :
    Studio g (o.job b.1).pair (o.job b.1).run (h.Ax (o.job b.1).summand) u :=
  ⟨(a.e b).z, p.v b.1, p.hu, p.hv b.1⟩

abbrev Dials (a : Roster g tag o) := (b : a.Packet) → ((o.job b.1).t g).Dial

def ground : Dials a := fun b => (p.S b).base

def printcoat (i : C) : Dials a := fun b =>
  if (a.e b).color = some i then (p.S b).tint else 0

def slate (D : Dials a) : a.r.R.Slate where
  t j := temp (D j.1) j.2
  ell := ∑ b, a.r.R.wt m b * (p.S b).reading (D b)

def plan : a.r.R.Plan a.r.g where
  early b := (p.S b).early
  late b := (p.S b).late
  root := p.slate p.ground
  coat i := p.slate (p.printcoat i)

def swatch : a.r.R.Swatches h where
  early b := (p.S b).swatch (p.S b).early
  late b := (p.S b).swatch (p.S b).late

lemma temp_zero {T : MeterTree} : temp (0 : T.Dial) = 0 := by
  simpa using temp_smul (T := T) 0 0

lemma coat (i : C) (b : a.Packet) (j) :
    (p.plan.coat i).t ⟨b, j⟩ =
      if (a.e b).color = some i then temp (p.S b).tint j else 0 := by
  change temp (p.printcoat i b) j = _
  rw [printcoat]
  split
  · rfl
  · rw [temp_zero, Pi.zero_apply]

lemma fit : p.plan.Fits a.r.level g.s u where
  early := ⟨fun b => (p.S b).smooth_early.diag,
    fun {b} => (p.S b).smooth_early.flow⟩
  late := ⟨fun b => (p.S b).smooth_late.diag,
    fun {b} => (p.S b).smooth_late.flow⟩
  root := fun j => (p.S j.1).base_bounds j.2
  coat i := by
    rintro ⟨b, j⟩
    erw [coat]
    split
    · exact (p.S b).tint_bounds j
    · exact ⟨le_rfl, mul_nonneg (by positivity) p.hu.le⟩
  inside {b j k} hne hjk := by
    obtain ⟨l, x, y⟩ := (p.S b).inside hne hjk
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (((a.e b).lit).symm.trans l)
    exact ⟨i, ((a.e b).group_eq_some j i).mpr ⟨hi, x⟩, ((a.e b).group_eq_some k i).mpr ⟨hi, y⟩⟩
  tied i {b j k} hjk := by
    erw [coat, coat]
    split
    · rename_i hi
      exact (p.S b).tied ((a.e b).on hi) (p.S b).base hjk
    · rfl
  isolated {i i' j} hne hj := by
    rcases j with ⟨b, j⟩
    obtain ⟨e, _⟩ := ((a.e b).group_eq_some j i').mp hj
    erw [coat, ite_eq_right]
    exact fun e' => hne (Option.some.inj (e'.symm.trans e))

lemma full (b : a.Packet) : p.plan.full b = (p.S b).coil.mat := (p.S b).multiply

/-- Paint installation. -/
structure Site (X : Library α h g.p) (x : a.r.R.Paint h g.p) : Prop where
  packet (b : a.Packet) : (p.S b).Canvas ((o.job b.1).view X) (x.packet b)

lemma site [GeoAPI] {X} (hx : p.v.Safe g.R g.s u X) : ∃ x, p.Site X x := by
  choose y hy using fun b => (p.S b).canvas (X := (o.job b.1).view X) (hx b.1)
  exact ⟨fun j => y j.1 j.2, ⟨hy⟩⟩

namespace Site

variable {p} {X : Library α h g.p} {x : a.r.R.Paint h g.p}
variable (cvs : p.Site X x)
include cvs

lemma reasonable (j : a.r.R.Slot) :
    (a.r.film tag X j).Sane ∧ (a.r.film tag X j).Bounded (body g.s) := by
  rw [a.film]
  exact (cvs.packet j.1).reasonable j.2

lemma presents : x.Presents g.s u p.plan p.swatch (a.r.film tag X) where
  valid j := by
    rw [a.film]
    exact (cvs.packet j.1).valid j.2
  early b := (cvs.packet b).ready (p.S b).smooth_early
  late b := (cvs.packet b).ready (p.S b).smooth_late

variable [GeoAPI] {r : p.v.Reports}

lemma secants (h : p.v.Good g.D g.K g.R X 1 r) (e : p.v.Exact r)
    (D : Dials a) (hd : ∀ b, D b = (p.S b).base ∨ D b = (p.S b).tint ∨ D b = 0) :
    Reel.Secants g.s u (x.bill m p.plan.full) p.plan.root.t (p.slate D) := by
  have test {t : ℝ} (ht : |t| ≤ (cap g.s)⁻¹) :
      0 ≤ p.plan.root.t + t • (p.slate D).t ∧
      x.bill m p.plan.full (p.plan.root.t + t • (p.slate D).t) =
        x.bill m p.plan.full p.plan.root.t + t * (p.slate D).ell := by
    have sc b := (cvs.packet b).secant (r := r b.1) (h b.1) (e b.1) (hd b) ht
    refine ⟨fun j => (sc j.1).1 j.2, ?_⟩
    have ell : (p.slate D).ell = ∑ b, a.r.R.wt m b * (p.S b).reading (D b) := rfl
    rw [Reel.Paint.bill, Reel.Paint.bill, ell, mul_sum, ←sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [p.full, mul_left_comm t, ←mul_add]
    exact congrArg _ (sc b).2
  have le : |(cap g.s)⁻¹| ≤ (cap g.s)⁻¹ := (abs_of_pos (by positivity)).le
  obtain ⟨aa, bb⟩ := test le
  have mi := test (t := -(cap g.s)⁻¹) (by rwa [abs_neg])
  rw [neg_smul, ← sub_eq_add_neg, neg_mul, ←sub_eq_add_neg] at mi
  exact Reel.secants_of_exact p.hu.le le_rfl (by growth [g.slack]) aa mi.1 bb mi.2

lemma price {t : ℝ} (ht : t ∈ Set.Icc 1 g.B) (h : p.v.Good g.D g.K g.R X t r) :
    |(x.bill m p.plan.full (t • p.plan.root.t) - t * p.plan.root.ell) -
      p.v.total g.q t r| + u / cap g.s ≤ u/g.B := by
  apply le_trans _ (show u/g.B^4*g.B + u / cap g.s ≤ u/g.B by growth [p.hu, g.slack])
  apply add_le_add _ le_rfl
  have ell : p.plan.root.ell = ∑ b, a.r.R.wt m b * (p.S b).reading (p.S b).base := rfl
  rw [Reel.Paint.bill, ell, mul_sum, Orders.Command.total,
    ← a.sum_packet (fun j => (p.v j).wage g.q (o.job j).run t (r j)),
    ← sum_sub_distrib, ←sum_sub_distrib]
  rw [mul_comm (u / _)]
  have := p.hu
  apply le_trans _ (mul_le_mul_of_nonneg_right a.valid.sum (by positivity))
  rw [sum_mul, ← a.sum_packet (fun _ => u/g.B^4)]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun b _ => ?_)
  rw [p.full, mul_left_comm t, ← mul_sub, mul_assoc (a.r.R.wt ..),
    ← mul_sub, abs_mul, abs_of_pos (a.r.R.wt_pos ..), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact rebill (p.S b) (cvs.packet b) (p.v b.1) rfl ht (r b.1) (h b.1)

lemma allows {H lo hi : ℝ} (test : p.v.Test g.D g.K g.R g.B u H X lo hi) :
    p.plan.Allows m g.s u H p.swatch (a.r.film tag X) lo hi where
  low := by
    rcases test.low with h|⟨t, r, ht, hg, hl⟩
    · exact .inl h
    refine .inr ⟨x, cvs.presents, t, zero_le_one.trans ht.1, ht.2.trans (by growth [g.slack]), ?_⟩
    have h := cvs.price ht hg
    rw [←le_sub_iff_add_le, abs_le] at h
    have hl' : lo ≤ p.v.total g.q t r - u/g.B := hl
    linarith only [hl', h]
  high := by
    rcases test.high with h|⟨r, hg, he, hh⟩
    · exact .inl h
    refine .inr ⟨x, cvs.presents, ?_, cvs.secants hg he p.ground (fun _ => Or.inl rfl),
      fun i => cvs.secants hg he (p.printcoat i) (fun b => Or.inr ?_)⟩
    · have h := cvs.price ⟨le_rfl, g.one.le.trans g.bulk⟩ hg
      rw [one_smul, one_mul, ← le_sub_iff_add_le, abs_le] at h
      have hh' : p.v.total g.q 1 r + u/g.B ≤ hi := hh
      linarith only [hh', h]
    · erw [printcoat]
      split
      · exact .inl rfl
      · exact .inr rfl

end Site
end Production
end OAI.NumberTheory.Langlands.LatticeModifications.Engine

