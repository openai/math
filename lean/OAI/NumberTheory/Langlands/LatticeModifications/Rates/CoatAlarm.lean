module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.VaultCoat
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.BaySignals
import OAI.Combinatorics.Langlands.GapSup
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# One alarm per color

To get coat security, choose a probe ray for each bank, and an integral
cost on the combined ray. For the coat color, require the alarm: a
numeric certificate between each detector and some point on the probe
ray, paying also for pruning fuzz. On the free bank just probe against
tested echoes. Ensure that the other colors are passive.

This yields a pair of tail cylinders for the shielding test: one absorbs
the cost of the detector, the other sets support, and the cost on the
combined ray ensures intersection falls inside the billing kernel.
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands Combinatorics.Langlands

open scoped Ac
open Lab Bays

variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
variable {m : Micro} {B : ℝ} {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {h : Chassis c}

open EN Real

variable {G : Geo K} {L : Lab K}

def Alarm (a : Arcade m B) (y : Echo G L) (q : ℝ) (x : Echo G L) (w : ℝ) :=
  ∃ (t D : ℝ), 0 < t ∧ 0 < D ∧ D ≤ B^3 * a.u ∧
    a.H + t*q + (D * (w+B⁻¹) + workerClock m * dist 0 (y.point t)^2 / (2*D)) ≤
      x.due m 0 (y.point t)

def AllowsFree (a : Arcade m B) (y : Echo G L) (q : ℝ) (x : Echo G L) :=
  ∃ t : ℝ, 0 < t ∧ √(workerClock m) * dist 0 (y.point t) ≤ a.u * B^10 ∧
    a.H + t*q + a.tick ≤ x.due m 0 (y.point t)

variable [BT.AptAPI.{0}] [TangentAPI.{0,0}] [ResidueKit.{0}]
  {a : Arcade m B} {v : Vocalist A p C}

lemma Alarm.gap_pruning (hv : v.Valid)
    {x y : Echo v.geo L} {q w E : ℝ}
    (al : Alarm a y q x w) (hx : x.energy m = E) :
    gap (genRed a.H (pruning v.vox x E w)) (genRed a.H (tailCut v y q))
      ≤ a.u * netFog m B E := by
  obtain ⟨t,D,ht,hd,hD,cost⟩ := al
  have k : 0 < workerClock m / D := by positivity
  refine ((pruning_bond hx w).blackout_stamp hv y ht k cost a.Hpos.le).through.trans ?_
  rw [toll]
  have e : -workerClock m * (E / 2 - w) - workerClock m / D *
      (D * (w + B⁻¹) + workerClock m * dist 0 (y.point t)^2 / (2*D)) +
      (workerClock m / D * dist 0 (y.point t))^2 / 2 =
      -workerClock m * (E/2+B⁻¹) := by field_simp; ring
  rw [e, div_eq_mul_inv, mul_comm]
  refine mul_le_mul ?_ ?_ (by positivity) a.pos.le
  · growth [a.data,a.pos,hd,hD]
  · rw [netFog]
    apply exp_le_exp.mpr
    refine mul_le_mul_of_nonpos_left (add_le_add le_rfl ?_) (by simp; positivity)
    growth [a.riches]

lemma Haze.alarm (hv : v.Valid)
    {E : ℝ} {k : v.vox.cuts L} {n : Net v.geo L} (hn : n.Fits m E)
    {y : Echo v.geo L} {q : ℝ}
    (h : Haze v.vox m B a.H E k n) (ha : ∀ j, Alarm a y q (n.ray j) (n.loss j)) :
    gap (genRed a.H k) (genRed a.H (tailCut v y q))
      ≤ a.dust * quota m (tag B E) := by
  refine (gap_triangle ..).trans ((add_le_add h ((gap_sup_left ..).trans
    (Finset.sum_le_sum fun j _ => (ha j).gap_pruning hv (hn.energy j)))).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← mul_assoc,← add_mul,
    netFog, show E/2 + 1/B^20 = (1/B^20 + extra B) + tag B E by unfold tag; ring,
    ← quota,quota_add,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  growth unfold [quota,extra,pot,Arcade.dust,Arcade.tiny,Arcade.tip]
    [a.data,a.scope,hn.count,Nat.cast_nonneg (α:=ℝ) (Fintype.card n.Idx)]

namespace Vault

variable {r : Vault A h m B} {f : Registrar (v.rep.wire r.work)}
  {k : r.M.Cuts v.vox} {i : r.g.Color}

open Classical

theorem Valid.shield (h : r.Valid v)
    {y : ∀ j, Echo v.geo (r.bank j)}
    {q q₀ c : ℝ} {n : Net v.geo (r.bank (some i))}
    (hn : n.Fits m (r.energy v (some i)))
    (sm : r.b.Small B k a.H i n)
    (al : ∀ j, Alarm a (y (some i)) q (n.ray j) (n.loss j))
    (free : ∀ x, r.Test v x → AllowsFree a (y none) q₀ (r.echo v x none))
    (idle : ∀ j, j ≠ i → y (some j) = 0)
    (bill : ∀ t, 0 < t → Admits v f.f ((signal r.bank y).point t) (t*c))
    (cost : c < q₀ + q) :
    r.Shield v a f k i := by
  let u (j : r.Index) := j.elim q₀ fun j => if j = i then q else 0
  refine ⟨fun j => tailCut v (y j) (u j), ?_, ?_, ?_, ?_⟩
  · intro j ne
    simpa [idle j ne,u,ne] using tailCut.zero h.singer (r.bank (some j))
  · refine Admits.kill h.singer a.Hpos bill (tailCut.signal_le h.singer ..) ?_
    simpa [Fintype.sum_option,u] using cost
  · simpa [u,credit] using Haze.alarm h.singer hn sm al
  · intro x hx
    obtain ⟨t,ht,d,c⟩ := free x hx
    refine ((slip_bond B (h.tunes hx none)).blackout h.singer (y none) ht a.streets
      d c a.Hpos.le).through.trans ?_
    exact mul_le_mul_of_nonneg_right a.ticket_dust (by positivity)

end Vault
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
