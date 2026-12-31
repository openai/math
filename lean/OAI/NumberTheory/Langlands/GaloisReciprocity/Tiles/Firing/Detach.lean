module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing.Vapor
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing.Stay
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
# A disjoint sample for mismatch

The sampling law can simultaneously supply two successes with toggled
band choices. So either copy of any band can be freed for comparisons.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing

open Analysis.Langlands

open Logic.Langlands.Pulse Real
open scoped BigOperators

variable [Scope] [Clock]

section

variable [Tick] {L : Mill} {A : Alphabet} {r : Recipe L A}

lemma detached {b : Band} (s : Side) {d : (plan r).Draw} (g : pass r d)
    (a : ∀ i, Disjoint (r.band (i,(d.pick i).1)).times b.times) :
    d.source.Apart (b.shape L.D s) := by
  obtain ⟨_,_,_,g⟩ := g
  refine g.partition.ae.mono fun z hz => or_iff_not_imp_right.mpr fun nz => ?_
  rw [hz]
  refine Finset.sum_eq_zero fun i _ => ?_
  change ((r.band (i,(d.pick i).1)).shape L.D r.side).thick z = 0
  by_contra h
  exact Set.disjoint_left.mp (a i) (Band.mem_support h).1 (Band.mem_support nz).1

lemma dodge (w : L.Works) (v : (plan r).Valid dial) {b : Band}
    (a : ∃ i : r.row, ∀ j, j ≠ i → Disjoint (r.band j).times b.times) :
    ∃ d : (plan r).Draw, pass r d ∧ d.source.Apart (b.shape L.D r.side) := by
  obtain ⟨⟨i,bit⟩,a⟩ := a
  let flip : Equiv.Perm Bool := ⟨Bool.not,Bool.not, Bool.not_not, Bool.not_not⟩
  let p (i) : Equiv.Perm ((plan r).Ω i) := flip.prodCongr (Equiv.refl _)
  obtain ⟨d,e,f,g,swap⟩ := w.sampling.both _ _ v p (fun _ _ => rfl)
  have : ∃ d : (plan r).Draw, d.Good dial 3 ∧ (d.pick i).1 ≠ bit := by
    by_cases t : (d.pick i).1 = bit
    · refine ⟨e,g,?_⟩
      erw [swap]
      change Bool.not (d.pick i).1 ≠ bit
      rw [t]
      cases bit <;> decide
    · exact ⟨d,f,t⟩
  obtain ⟨d,f,t⟩ := this
  have h : pass r d := ⟨3, by norm_num, le_rfl, f⟩
  refine ⟨d,h,detached _ h (fun j => a _ ?_)⟩
  simpa only [ne_eq,Prod.mk.injEq] using
    (show ¬ (j = i ∧ (d.pick j).1 = bit) by rintro ⟨rfl,e⟩; exact t e)

end

variable {L : ∀ [Tick], Mill} {A : ∀ [Tick], Alphabet}
variable {r : ∀ [Tick], Recipe L A}

variable {b c : ∀ [Tick], Band} {t : ∀ [Tick], Side}

lemma Setup.burn_small (h : Setup r) (hb : Bench L r.side b) :
    Moderate fuel (glim (burn r b)) := by
  have n := credit.moderate.trans h.size
  unfold burn
  rw [glim_add,glim_add,glim_abs,glim_mul,glim_mul,glim_ofNat]
  exact (((credit.moderate.trans hb.energy).abs).add
    ((limited_ofNat _).moderate.mul n)).add (n.mul h.reserve_small)

namespace Success

variable {d : ∀ [Tick], (plan r).Draw}
variable (h : Success d)
include h

lemma mismatch (hb : Bench L r.side b) (hc : Bench L t c)
    (a : Often (∃ i : r.row, ∀ j, j ≠ i → Disjoint (r.band j).times b.times))
    (g : Often (∀ i, Disjoint (r.band i).times c.times))
    {ι : ∀ [Tick], Type} [∀ [Tick], Fintype ι] (D : ∀ [Tick], ι → Shot)
    (spray : Often (Shot.Spray D L.K)) :
    ∃ z : ∀ [Tick], L.F.board.Flag A, Hazy d.y z ∧ Fits z ∧
      Costs fuel (r.tank b) ((L.fee r.side b).toll cap ((L.atBand r.side b).flag z)) ∧
      Moderate fuel (glim (friction (b.shape L.D r.side) (c.shape L.D t) D z / r.tank b)) := by
  have : Often (∃ d : (plan r).Draw, pass r d ∧ d.source.Apart (b.shape L.D r.side)) := by
    pulse [h.works,h.valid,a] with w v a
    exact dodge w v a
  obtain ⟨e,E⟩ := often_exists.mp this
  have k : Success e := ⟨h.toSetup, by pulse [E] with E; exact E.1⟩
  refine ⟨_, h.stable k, k.fits, ⟨2*cap * burn r b, ?_, ?_⟩, ?_⟩
  · rw [glim_mul]
    exact two_cap.mul (h.burn_small hb)
  · pulse [h.law,fuel_pos,k.charged,hb.good,hb.reg,E] with l f z b rb s
    exact echo l f z b rb s.2
  · have m : Moderate fuel (glim ((2*cap)^2 * 4 * burn r b)) := by
      rw [glim_mul,glim_mul,glim_pow,glim_ofNat]
      exact ((two_cap.pow 2).mul (limited_ofNat _).moderate).mul (h.burn_small hb)
    apply m.of_abs_le
    pulse [h.law,fuel_pos,k.charged,hb.good,hb.reg,hc.good,hc.reg,E,g,spray]
      with l f z gb rb gc rc s g sp
    obtain ⟨nn,u⟩ := loss l f z gb rb s.2 rc (detached _ s.1 (fun _ => g _)) (gc.short ..) D sp
    have p : 0 < r.tank b :=
      mul_pos (add_pos gb.mp l.mpos) (add_pos (gb.other_pos _) l.crest_pos)
    rw [abs_of_nonneg (div_nonneg nn p.le)]
    exact ((div_le_iff₀ p).mpr u).trans (le_abs_self _)

end Success

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing
