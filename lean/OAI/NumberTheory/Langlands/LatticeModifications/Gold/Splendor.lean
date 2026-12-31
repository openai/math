module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Majesty
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.SalaryLive
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Star
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Stage

/-! # PC delivers Majesty -/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold



section restriction
open Pane

private def clipLaw (b : Law) (j : ℝ) (hj : 0 < j) (ok : b.ok j) : Law where
  J := j
  pos := hj
  B := b.B
  zero := b.zero
  mono := b.mono.mono (Icc_subset_Icc le_rfl ok.2)
  cont := b.cont.mono (Icc_subset_Icc le_rfl ok.2)

private lemma shorten {A Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]
    [GeneralizedBooleanAlgebra A]
    {M : Λ} {L : A → ℝ → ℝ → Λ} {μ} {b c : Law} (h : View M L μ b)
    (sub : c.J ≤ b.J) (eq : EqOn c.B b.B (Icc 0 c.J)) : View M L μ c where
  toLens := h.toLens
  fence a := {
    toReach := h.reach a
    nonneg := h.nonneg a
    bound := by
      intro j hj
      rw [eq hj]
      exact (h.fence a).bound ⟨hj.1,hj.2.trans sub⟩ }
  attain {j t} hj ht := by
    have e : c.area j = b.area j := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hj.1]
      exact eq.mono (Icc_subset_Icc le_rfl hj.2)
    rw [e]
    exact h.attain ⟨hj.1,hj.2.trans sub⟩ ht

end restriction

open PIT Supply Custodian Clerk Ministry
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
  {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}
  [Serre.Available.{0}]
  {Q : Floor r h e}
  {paint : Worth.Paint S r} {x : Qty} {b : Batch M.N} {j : ℝ}

variable [PrintingKit] (bank : Bank Q paint)

include bank in
private lemma salary_quote {a m c} (v : Speaking r x a m c) :
    Salary Q a (c/Q.W) (filmCut r (dial Q) Q.screen a) := by
  have f := bank.famous v
  change Salary Q _ _ ((vendor Q).ballad a)
  refine ⟨⟨f.toListens,f.penalty,?_,f.ballad_inf,?_⟩,?_⟩
  · intro k hk
    rw [← zero_add (fun _ ↦ k)]
    exact f.ballad_push .zero hk
  · intro u hu k hk
    have h := f.clip .zero hu hk
    rw [sup_eq_right.mpr (hu.erase hk).nonneg] at h
    exact h
  · exact bank.basic.printing.page v.buyer.toPlainPage

omit [Serre.Available] [PrintingKit] in
private lemma small_toll (q : Q.Basic) {d f} (hf : e.P.O.Valid f) :
    SmallFee (e.toll d f) := (valid_small (q.good false) hf).comp _

set_option backward.isDefEq.respectTransparency.types false in
omit [PrintingKit] in
private lemma salary_movie (q : Q.Basic) {z}
    (w : Salary Q (pick r L x b).a z (filmCut r (dial Q) Q.screen (pick r L x b).a))
    {d f} (hf : e.P.O.Valid f) {law : Pane.Law}
    (view : (movie Q x b d f).View (Worth.mass Ω) law) :
    (salary Ω (filmCut r (dial Q) Q.screen (pick r L x b).a)).Royal
      (e.toll d f) (movie Q x b d f).M (movie Q x b d f).L (Worth.mass Ω) law where
  flat := flat (small_toll q hf)
  root := w.paid (small_toll q hf)
  view := view
  atStep c j t _ hj ht := by
    have p : SmallFee (Worth.link s (Ω ⊓ c) j t) := by
      have h := (mul_pos hj ht).le
      exact ⟨fun x ↦ by rw [Pi.zero_apply]; unfold Worth.link; split <;> simp [h],
        _,h, fun x ↦ by unfold Worth.link; split <;> simp [h]⟩
    unfold Duty.step
    convert w.paid ((small_toll (d := d) q hf).add p) using 2
    ext
    simp only [Duty.charge,salary,fit,mem_ofPred_eq,Pi.add_apply,Worth.link]
    apply congrArg (_ + ·)
    split
    next h => rw [ite_eq_left (h.resolve_left (not_le.mpr ht))]
    next h => rw [ite_eq_right (fun z ↦ h (.inr z))]
    rfl

variable [PeriodKit]
include bank

theorem splendor (k : Bullion Q) (u : Aura Q paint) : Splendor Q paint where
  basic := k.paid.toBasic
  aura := u
  wages {x b j} v bro := by
    obtain ⟨⟨m,c,h⟩,p,-⟩ := bank.wind.swap.picked v
    have free : Fund Q paint false 0 x j := Or.inl ⟨rfl,bro⟩
    obtain ⟨a,ha,-,fa⟩ := u.billed h p free
    let law := clipLaw a j bro.pos ha
    have w := salary_quote bank h
    let D := salary Ω (filmCut r (dial Q) Q.screen (pick r L x b).a)
    have roy {d f} (fund : Fund Q paint d f x j) :
        D.Royal (e.toll d f) (movie Q x b d f).M (movie Q x b d f).L (Worth.mass Ω) law := by
      obtain ⟨b,hb,view,fb⟩ := u.billed h p fund
      exact salary_movie k.paid.toBasic w (fund_valid k.paid.toBasic fund) (shorten view hb.2 <| fun x hx ↦
        (fa x ⟨hx.1,hx.2.trans ha.2⟩).trans (fb x ⟨hx.1,hx.2.trans hb.2⟩).symm)
    have lust := w.lustrous k bro.white h.buyer.toPlainPage p
    refine ⟨D,law,⟨bro.pos.le,le_rfl⟩,bro.pos,⟨_,_,_,w,rfl⟩,
      lust,⟨lust.pair.toLaw,w.wood k.yew true,?_⟩,
      fun hf ↦ ⟨flat (small_toll k.paid.toBasic hf),w.paid (small_toll k.paid.toBasic hf)⟩,roy,roy free⟩
    intro f g hf hg
    rw [show (fun z : s.Pair ↦ f z.2 + g z.1) = (fun z ↦ _) from
      funext fun _ ↦ add_comm .., lust.pair.cartesian hg hf, add_comm]

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
