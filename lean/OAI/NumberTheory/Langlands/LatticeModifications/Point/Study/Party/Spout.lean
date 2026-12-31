module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Camera.Trough
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Study.Ceremony
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayCompose

/-!
# Earning auction prices by camera

Measured at unit width per coupon-height unit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Study.Party

open CategoryTheory.Langlands
open Insertion Supply _root_.Filter

variable {I F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}]
  {o : Beacon B I} {l : S.Scope o.p} {s : Study l I} {D : Dress}
  (P : s.Party o D)

def Channels (H : ℝ) (claim : (Σ j, s.sites D j) → ℝ → ℝ → Prop) :=
  ∀ δ > 0, δ < 1 → ∀ᶠ j in s.U.f,
    Terms (fun x => P.image j H x) 1 H
      ((1 - δ) * (s.stock D j).bill) (δ * (s.stock D j).bill)
      (fun x => claim ⟨j,x⟩)

variable {P}
  {H : ℝ} {claim : (Σ j, s.sites D j) → ℝ → ℝ → Prop}

lemma Channels.quoteWater (h : P.Channels H claim) :
    Quote P.masked P.surplus H claim := by
  have u := (s.evening o D).unit_pos
  have bp (j : I) : 0 < (s.stock D j).bill :=
    pos_of_mul_pos_left (P.unit j ▸ (s.day o D).unit_pos j) (u j).le
  refine ⟨?_, ?_⟩
  · unfold masked surplus roll
    rw [SaleBook.mask_writes]
    funext s
    simp only [SaleBook.Writes,Capsule.book_load,P.mass,P.unit,mul_div_mul_left _ _ (bp _).ne']
  intro δ hd hd1
  obtain ⟨k,b⟩ := P.he.cut_le
  let n := max 1 (k+k)
  have n1 : 1 ≤ n := le_max_left ..
  have n0 : 0 < n := zero_lt_one.trans_le n1
  have e := div_le_self hd.le n1
  filter_upwards [b,P.v.wide H,h _ (div_pos hd n0) (e.trans_lt hd1)]
    with j bnd wide pay
  change Invoice
    (fun x r' => (P.full j).push (P.v.W j) (genTail _ (P.v.width j * r') ((s.day o D).cut j x)))
    (fun x r' => genTail _ (P.v.width j * r') ((s.evening o D).cut j x)) (fun _ => (s.evening o D).mass j) _
    ((1-δ) * ((P.v.width j * (s.day o D).unit j) / (P.v.width j * (s.evening o D).unit j)))
    (δ * ((P.v.width j * (s.day o D).unit j) / (s.evening o D).unit j)) _
  simp only [P.width,one_mul] at wide ⊢
  rw [P.unit, mul_div_cancel_right₀ _ (u j).ne']
  have pb := bp j
  have t : 0 ≤ δ/n * (s.stock D j).bill := by positivity
  refine (Camera.trough _ (P.cut j) pay
    (mul_nonneg (sub_nonneg.mpr (e.trans hd1.le)) pb.le) t wide bnd).mono
      (fun _ => ((s.evening o D).mass_pos _).le)
      (mul_le_mul_of_nonneg_right (sub_le_sub_left e _) pb.le) ?_
  apply (mul_le_mul_of_nonneg_left (show k+k ≤ n from le_max_right ..) t).trans
  rw [mul_right_comm,div_mul_cancel₀ _ n0.ne']

section
variable [Serre.Available.{0}]
lemma Channels.pricing {Z : Set (s.dome D)} {low high}
    (h : P.Channels H claim) (hH : 0 ≤ H)
    (e : LocalPrices claim Z H low high) :
    Pricing P.dance P.backing Z H low high :=
  h.quoteWater.pricing hH e

end

open Rates

/-- Channels from terms, with standard stock earnings and toll. -/
lemma channels
    (fast : Tendsto (fun i => (s.m D i).M) s.U.f atTop)
    (sm : Tendsto (fun i => super (s.m D i)) s.U.f (nhds 0))
    (u : ℝ)
    (h : ∀ᶠ j in s.U.f,
      Terms (fun x => P.image j H x) 1 H
        (s.stock D j).target ((s.stock D j).toll u) (fun x => claim ⟨j,x⟩)) :
    P.Channels H claim := by
  intro δ hd _
  have m : Tendsto (s.m D) s.U.f (comap Micro.M atTop) := tendsto_comap_iff.mpr fast
  have pay : ∀ᶠ i in s.U.f,
      (1-δ)*(s.stock D i).bill ≤ (s.stock D i).target ∧
      (s.stock D i).toll u ≤ δ * (s.stock D i).bill := by
    filter_upwards [m.eventually D.take.few, m.eventually Stock.target_close,
      (tendsto_inv_atTop_zero.comp fast).eventually (ge_mem_nhds hd),
      (sm.mul_const u).eventually (ge_mem_nhds (by simpa using hd))] with i few c e k
    refine ⟨le_trans ?_ (c _ (few Badge.chip)), ?_⟩
    · exact mul_le_mul_of_nonneg_right (sub_le_sub_left e _) (Stock.bill_pos _).le
    · rw [Stock.toll,mul_assoc,mul_comm δ]
      exact (mul_le_mul_of_nonneg_left k (Stock.target_pos _).le).trans
        (mul_le_mul_of_nonneg_right (Stock.target_le_bill _) hd.le)
  filter_upwards [pay,h] with j e p s l u c
  exact (p s l u c).mono (Stock.target_pos _).le e.1 le_rfl le_rfl e.2
