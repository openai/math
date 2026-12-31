module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Vigil
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.StampCost
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost
import OAI.NumberTheory.Langlands.DepthCuts

/-! # Authorization: exact delivery -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open Filter

open scoped Ac
set_option autoImplicit false

section
open Epic Mirror
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  {g : Gear} {B : g.N} {X : FB C} {σ : Stamp g B X}

lemma pull_dual (sh : σ.Shifts) (t : ℝ) (s) :
    σ.sp ((tau t _).pull s) = (tau t _).push (σ.sp s) := by
  have tbot : σ.sp ⊤ = ⊥ := by
    apply bot_unique
    exact (σ.antitone le_top).trans (((σ.sp_ker _).trans (g.g.killed B)).le)
  have kr : σ.sp (tau t _).range = (tau t _).ker := by
    rw [← Mor.push_top, sh.tau, tbot, Mor.pull_bot]
  have k : σ.sp ((tau t _).pull s) ≤ (tau t _).range := by
    rw [tau_range, ← σ.sp_ker, ← tau_ker]
    exact σ.antitone (Mor.ker_le_pull ..)
  rw [← inf_eq_left.mpr k, ← Mor.push_pull, ← sh.tau, Mor.push_pull, σ.sp_inf,
    kr, ← Mor.pull_push, Mor.push_pull,
    inf_eq_left.mpr (Mor.push_le_range ..)]

end

namespace Vigil
open Supply Custodian Lander
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {sc : Script} {P : Plate l E sc}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

variable {v : Vigil x U y} {i j : I} {h : ℝ} {A : Badges} {r : v.Fee} {B : v.Strip A}

abbrev ship (v : Vigil x U y) (j : I) (A : Badges) :=
  (v.gear j).c.ev.map ((v.k j).send A)

/-- Raise inside native. -/
def raise (v : Vigil x U y) (t : ℝ) (A : Badges) (B : v.Strip A) : v.Strip A :=
  fun j => native v.k A j ⊓ (tau t _).pull (B j)

namespace Backed
variable (bk : v.Backed i j h) (ok : v.ok i A)
include bk ok

lemma epic : (v.ship j A).Epic := by
  obtain ⟨f,e⟩ := bk.sparks.epi A ok.subset
  apply Mor.Epic.of_seq (f := (v.gear j).c.ev.map f)
  rw [ship, ← (v.gear j).c.ev.map_seq, e, (v.gear j).c.ev.map_aid]
  exact (Mor.IsIso.aid _).epic

lemma ker : (v.ship j A).ker = dual v.k A (native v.k A) j :=
  bk.sparks.ker A ok.subset

lemma high (le : B ≤ native v.k A) :
    pre v.k A (v.issue A B) j = dual v.k A B j := by
  change (v.ship j A).pull ((v.ship j A).push _) = _
  rw [Mor.pull_push, bk.ker ok]
  exact sup_eq_left.mpr (((v.k j).stamp A).antitone (le j))

lemma issue_raise (t : ℝ) :
    v.issue A (v.raise t A B) j = (tau t _).push (v.issue A B j) := by
  change (v.ship j A).push (((v.k j).stamp A).sp (_ ⊓ _)) =
    (tau t _).push ((v.ship j A).push (((v.k j).stamp A).sp _))
  have k : (v.ship j A).ker = ((v.k j).stamp A).sp _ := bk.ker ok
  rw [Epic.Stamp.sp_inf, ← k, pull_dual (bk.sparks.shifts A ok.subset),
    Mor.push_sup, Mor.push_ker, bot_sup_eq, ← Mor.seq_push, tau_nat, Mor.seq_push]

lemma deliver (inside : B ≤ native v.k A) (ceiling : B j ≤ Depths.K h _) :
    v.Delivered j A B h where
  high := bk.high ok inside
  low := bk.high ok (fun _ => inf_le_left)
  keeps := by
    rw [← Depths.push_D h (bk.epic ok)]
    apply Mor.push_mono
    exact (((v.k j).stamp A).sp_ker h).ge.trans (((v.k j).stamp A).antitone ceiling)
  width := bk.issue_raise ok _

lemma delivered (f : v.Page (v.year i) A h r B) :
    v.Delivered j A B h :=
  bk.deliver ok f.inside (f.ceiling j)

end Backed

namespace Backed
variable (bk : v.Backed i j h) {X : (v.gear j).N}
include bk

lemma push (A : (v.gear j).c.Cut X) :
    (v.a.h j).showCut ((tau v.W _).push A) =
      ((v.a.lamps j).τ.app _).push ((v.a.h j).showCut A) := by
  rw [← bk.width, bk.sleeve.valid.push _ (bk.sal A), bk.sleeve.alpha]

lemma size (A B : (v.gear j).c.Cut X) :
    (v.a.lamps j).factor *
      len _ (((v.a.h j).showCut A).defect ((v.a.h j).showCut B)) =
        gap A B / v.W := by
  let g := bk.sleeve.valid
  rw [PIT.Lamp.len_defect, ← g.inf (bk.sal A) (bk.sal B),
    mul_sub, g.length (bk.sal A), g.length (bk.sal (A ⊓ B)),
    ← sub_div, bk.width]
  rfl

lemma cost (A B : (v.gear j).c.Cut X) :
    (v.a.lamps j).ν (((v.a.h j).showCut A).defect ((v.a.h j).showCut B)) =
      gap A B / v.W - gap ((tau v.W _).push A) B / v.W := by
  erw [PIT.Lamp.ν_defect, mul_sub, ← bk.push A, bk.size A B,
    bk.size ((tau v.W _).push A) B]

variable {b : Tokens}

lemma synced {Y : (v.gear j).N}
    {A B : (v.gear j).c.Cut X} {A' B' : (v.a.lamps j).Cut Y}
    (a : Sync (v.a.lamps j).Cut A' ((v.a.h j).showCut A))
    (b : Sync (v.a.lamps j).Cut B' ((v.a.h j).showCut B)) :
    (v.a.lamps j).ν (A'.defect B') =
      gap A B / v.W - gap ((tau v.W _).push A) B / v.W ∧
    (B = (tau v.W _).push A → B' = ((v.a.lamps j).τ.app _).push A') := by
  have e := a.src
  subst Y
  rw [a.eq, b.eq]
  exact ⟨bk.cost A B, fun h => h ▸ bk.push A⟩

lemma screen (seen : v.Seen j b) (d : v.Copy) :
    Sync (v.a.lamps j).Cut ((v.raw d).cut j b)
      ((v.a.h j).showCut (v.issue b.pay (d (v.year i) b.pay) j)) := by
  rw [← bk.same]
  exact Sync.map id (fun _ => (v.a.h j).showCut)
    (reseat_sync (g := v.gear j) seen.wire.symm _)

omit bk in
lemma delivered_gap (f : v.Delivered j A B h) :
    gap (v.issue A B j) (v.issue A (v.low A B) j) =
      ((v.k j).stamp A).factor * gap (v.low A B j) (B j) := by
  calc
    _ = gap (dual v.k A B j) (pre v.k A _ j) := (v.ship j A).gap_gc ..
    _ = _ := by rw [f.low]; exact ((v.k j).stamp A).gap_sp ..

lemma paid {d : v.Copy} (seen : v.Seen j b)
    (f : v.Delivered j b.pay (d (v.year i) b.pay) h) :
    v.Paid i j b d := by
  have s := bk.synced (bk.screen seen d) (bk.screen seen (v.lower d))
  refine ⟨bk.bands seen.enrolled, bk.screen seen, s.2 f.width, ?_⟩
  intro m munit
  dsimp only
  rw [s.1, ← f.width]
  unfold lower
  rw [gap_eq_zero.mpr le_rfl, zero_div, sub_zero, delivered_gap f, munit,
    mul_div_assoc, mul_div_mul_left _ _ ((v.k j).stamp b.pay).pos.ne']
  simp only [div_eq_mul_inv, mul_inv, mul_assoc]

end Backed

end Vigil
end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
