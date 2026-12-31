module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Doublet
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.MaskPrice
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.RingDust
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.SlateGlass

import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayCompose
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Worker pricing vault

The vault of a stock program includes its press. We ask here for
readiness guarantees at the banks, plus solvency: it has a float
within the rectangles, at every tested scale. Pricing the work
register then suffices. (Achieving solvency will involve heating the
stock.)
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open Lab Bays

variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
variable {m : Micro} {B : ℝ} {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {h : Chassis c}

structure Vault (A : RateAtlas K) (h : Chassis c) (m : Micro) (B : ℝ) where
  w : Stock m
  R : Reel c
  hire : Hire w R
  b : Band h R
  L : ℝ
  g : R.Groups
  M : b.Layout A g w

/-- Global charge before multiplying by work weight. -/
def Arcade.ash (a : Arcade m B) := B^10 * a.dust

lemma Arcade.ash_pos (a : Arcade m B) : 0 < a.ash :=
  mul_pos (pow_pos a.cash.pos _) a.dust_pos
positivity_by Arcade.ash _ using Arcade.ash_pos

namespace Vault

variable (r : Vault A h m B) (v : Vocalist A p C)

abbrev bank := r.b.bank A r.g
abbrev work := pack r.bank
abbrev Index := Option r.g.Color

abbrev Test := r.hire.Testable (h := h) v.vox r.L

abbrev energy := r.b.energy v.choir m r.g

abbrev echo (x : r.w.Songs h p) := r.b.echo v.choir r.g (r.hire.film x)

def slips (x : r.w.Songs h p) : PartsCut v.rep r.bank :=
  fun i => slip v B (r.energy v i) (r.echo v x i)

def cache (x : r.w.Songs h p) := mat v.rep r.bank (r.slips v x)

def credit (i : r.Index) := quota m (tag B (r.energy v i))
def weight := ∏ i, r.credit v i

lemma credit_pos (i : r.Index) : 0 < r.credit v i := quota_pos ..

lemma weight_pos : 0 < r.weight v := Finset.prod_pos fun i _ => credit_pos r v i

positivity_by weight _ _ using weight_pos
positivity_by credit _ _ _ using credit_pos

/-- Global charge. -/
def purse (a : Arcade m B) := a.ash * r.weight v

lemma purse_pos (a : Arcade m B) : 0 < r.purse v a := by unfold purse; positivity
positivity_by purse _ _ _ using purse_pos

/-- Allowed charge in stock pricing; a margin of room. -/
def stipend (a : Arcade m B) := r.w.toll a.u / 100

lemma stipend_pos (a : Arcade m B) : 0 < r.stipend a := by
  unfold stipend Stock.toll
  positivity
positivity_by stipend _ _ using stipend_pos

/-- Prepared image of the ticket. -/
abbrev locker (f : r.M.Prep v.vox) (H : ℝ) (x : r.w.Songs h p) :=
  ((win H).map f).push (r.w.ticket v.vox H x)

structure Valid : Prop where
  singer : v.Valid
  fast : BrashM m
  cash : Brash m B
  count : Fintype.card r.g.Color ≤ B
  size (i) : r.energy v i ≤ B^2
  tunes {x} (hx : r.Test v x) (i) : (r.echo v x i).energy m = r.energy v i
  rank {x} : r.Test v x → rk (r.w.coupon v.vox x) = r.w.target

structure Solvent (f : r.M.Prep v.vox) : Prop extends r.Valid v where
  funds (a : Arcade m B) : ∃ w : ℝ, a.ash * (r.weight v * w) ≤ r.stipend a ∧
    ∀ x, r.Test v x →
      ∃ t, rk t ≤ w ∧ Floats (r.M.vaultBox v (r.cache v x) t)
        (r.locker v f a.H x) r.w.target a.bump (r.stipend a)

variable {r v}

lemma Valid.simple (h : r.Valid v) : Simple v.rep := by
  intro L
  rw [Sb.rk_top]
  exact h.singer.vocal.length _

variable [BT.AptAPI.{0}]

lemma Valid.slips (h : r.Valid v) {x} (hx : r.Test v x) (i : r.Index) :
    rk (r.slips v x i) ≤ r.credit v i :=
  (slip_bond _ (h.tunes hx i)).size h.singer

lemma Valid.rank_cache (h : r.Valid v) {x} (hx : r.Test v x) :
    rk (r.cache v x) ≤ r.weight v :=
  mat_le _ _ h.simple (h.slips hx)

abbrev chargeMap (r : Vault A h m B) (v : Vocalist A p C) (f : r.M.Prep v.vox)
    (g : Registrar (v.rep.wire r.work)) :=
  f ≫ₐ (r.M.supplement v g).f

abbrev Deals (r : Vault A h m B) (v : Vocalist A p C) (a : Arcade m B)
    (g : Registrar (v.rep.wire r.work)) (x : r.w.Songs h p) (l u : ℝ) :=
  g.Deal a.H (r.cache v x) a.bump l u (r.purse v a)

variable {f : r.M.Prep v.vox} {g : Registrar (v.rep.wire r.work)}
  {a : Arcade m B}

lemma Solvent.invoice (h : r.Solvent v f) {x} (hx : r.Test v x)
    {l u : ℝ} (d : r.Deals v a g x l u) :
    Invoice a.H
      (((win a.H).map (r.chargeMap v f g)).push (r.w.ticket v.vox a.H x))
      r.w.target l u (4 * r.stipend a) := by
  rw [chargeMap,AF.map_seq,Mor.seq_push]
  obtain ⟨w,hb,F⟩ := h.funds a
  obtain ⟨t,ht,float⟩ := F x hx
  exact float.invoice ((r.M.supplement_deal v h.simple (h.rank_cache hx)
    ht d).weakens hb) a.Hpos.le

variable {k : r.M.Cuts v.vox}

abbrev screen (r : Vault A h m B) (v : Vocalist A p C) (k : r.M.Cuts v.vox) :=
  curtain v.rep r.bank (r.M.allCuts v k)

lemma Solvent.seals (h : r.Solvent v f) {x} (hx : r.Test v x) {l : ℝ}
    (d : Blackout (genRed a.H (r.cache v x)) (genRed a.H (r.screen v k)) l (r.purse v a)) :
    Sealed (((win a.H).map (r.M.mask f k)).push (r.w.ticket v.vox a.H x))
      l (r.w.toll a.u) := by
  obtain ⟨w,hb,F⟩ := h.funds a
  obtain ⟨t,ht,float⟩ := F x hx
  have z := r.M.supplement_blackout v h.simple (h.rank_cache hx) ht d
  refine Blackout.seals (killed_win ..) ((win a.H).map f) _ _ (r.M.ker_mask_win f k _).ge ?_
  rw [r.M.denom_eq v]
  refine (z.edit float.canopy).trans ?_
  have := r.stipend_pos a
  unfold stipend at *
  linarith only [this,hb]

variable {ι : Type} [Fintype ι] {x : ι → r.w.Songs h p} {l u : ι → ℝ}

lemma Solvent.pays (h : r.Solvent v f) (hx : ∀ i, r.Test v (x i))
    (q : g.Secure a.H (fun i => r.cache v (x i)) (r.screen v k) (r.purse v a))
    (d : ∀ i, r.Deals v a g (x i) (l i) (u i)) :
    Pays a.H (fun i => ((win a.H).map (r.M.mask f k)).push (r.w.ticket v.vox a.H (x i)))
      r.w.target l u (r.w.toll a.u) := by
  obtain ⟨w,hb,F⟩ := h.funds a
  choose t ht float using fun i => F (x i) (hx i)
  have z := r.M.supplement_secure v h.simple (fun i => h.rank_cache (hx i)) ht q
    (r.purse_pos v a).le
  have zp := r.stipend_pos a
  have cost : 7*r.stipend a ≤ r.w.toll a.u := by unfold stipend at *; linarith only [zp]
  refine Pays.mono ?_ r.w.target_pos.le le_rfl le_rfl le_rfl cost
  rw [← credits_kernel_iff _ (killed_win ..) (killed_win ..), Press.ker_mask_win,
    credits_pull_iff _ (killed_win ..) (killed_win ..),r.M.denom_eq v]
  exact (z.weakens hb).credits float (fun i =>
    (r.M.supplement_deal v h.simple (h.rank_cache (hx i)) (ht i) (d i)).weakens hb)
      a.Hpos.le zp.le

/-- A work-register deal, charging the limit if possible.
Ask only provided if the quoted high fee is below the
desired width H (which can differ from the reference width). -/
structure RangeDeal (r : Vault A h m B) (v : Vocalist A p C) (a : Arcade m B)
    (g : Registrar (v.rep.wire r.work)) (H : ℝ) (x : r.w.Songs h p) (l u : ℝ) : Prop where
  bid : g.Quotes a.H false (r.cache v x) l (r.purse v a)
  ask : u < H → g.Quotes a.H true (r.cache v x)
    (min a.limit u - a.bump) (r.purse v a)

lemma RangeDeal.deals {x : r.w.Songs h p} {l u : ℝ} (d : r.RangeDeal v a g a.H x l u) :
    r.Deals v a g x l u :=
  ⟨d.bid, fun lt => Exhibit.weaken (d.ask lt)
    (sub_le_sub (min_le_right ..) le_rfl) le_rfl⟩

lemma Solvent.range (h : r.Solvent v f) (hx : ∀ i, r.Test v (x i))
    (wide : a.H = a.u * B ^ 20) {H : ℝ} (hH : 0 ≤ H)
    (hl : ∀ i, l i ≤ a.limit)
    (d : ∀ i, r.RangeDeal v a g H (x i) (l i) (u i)) :
    Pays H (fun i => r.w.ticket v.vox H (x i)) r.w.target l u (r.w.toll (a.u + H)) := by
  have hh : a.limit < a.H := by growth unfold [Arcade.limit] [a.scope,wide]
  have he : 4*r.stipend a ≤ r.w.toll (a.u+H) := by
    growth unfold [stipend,Stock.toll] [a.pos,hH,r.w.target_pos,super_pos m]
  refine Pays.of_push ((win H).map (r.chargeMap v f g)) (pays_of_invoice ?_)
  intro i
  let data t := ((win t).map (r.chargeMap v f g)).push (r.w.ticket v.vox t (x i))
  have cap : thick (data H) ≤ r.w.target :=
    (thick_push_le ..).trans ((thick_genRed ..).trans (h.rank (hx i)).le)
  have nat {s t : ℝ} (le : s ≤ t) : (down _ le).push (data t) = data s := by
    unfold data Stock.ticket
    rw [← Mor.seq_push,← down_nat,Mor.seq_push,genRed_down]
  change Invoice H (data H) _ _ _ _
  constructor
  · rcases lt_or_ge (u i) H with lt|ge
    · have e : Exhibit a.H (data a.H) r.w.target (min a.limit (u i)) (4*r.stipend a) :=
        (h.invoice (hx i) ⟨(d i).bid,fun _ => (d i).ask lt⟩).toExhibit
      apply Exhibit.weaken _ (min_le_right a.limit _) le_rfl
      rcases le_total H a.H with g|g
      · rw [← nat g]
        exact (e.restrictWidth g).weaken le_rfl he
      · rw [← nat g] at e
        have hb := min_le_left a.limit (u i)
        apply e.enlarge (hb.trans_lt hh) cap
        growth unfold [stipend,Stock.toll,Arcade.limit]
          [a.scope,wide,g,hb,e.price,r.w.target_pos,super_pos m]
    · exact exhibit_of_pos (hH.trans ge) cap ((by positivity : 0 ≤ 4*r.stipend a).trans he)
        (fun lt => False.elim (ge.not_gt lt))
  · have e := (h.invoice (hx i) (u := a.H)
      ⟨(d i).bid,fun lt => False.elim (lt_irrefl _ lt)⟩).contain.weaken le_rfl he
    rcases le_total H a.H with g|g
    · rw [← nat g]; exact e.push _
    · rw [← sealed_down_iff g ((hl i).trans hh.le), nat]
      exact e

end Vault
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
