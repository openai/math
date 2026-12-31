module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.CashFront
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.ReturnSlip

import OAI.CategoryTheory.Langlands.Reduction

/-!
# Scanner and merchant gains through the stand

Given a stake carrying a generic coupon, obtain gains using
the front survival lemma and window-length returns.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open Real Depths

variable {m : Micro} {u H k δ c : ℝ}

structure Expense (m : Micro) (u H k δ : ℝ) : Prop where
  unit : 0 < u
  width : 0 ≤ H
  k_pos : 0 < k
  tail : exp (-(2*m.peak^2)) ≤ δ

lemma Expense.nn (p : Expense m u H k δ) : 0 ≤ δ := (exp_pos _).le.trans p.tail

lemma Expense.nn_div (p : Expense m u H k δ) : 0 ≤ δ/k := div_nonneg p.nn p.k_pos.le

open scoped Ac
open EN LForm.Cell

variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  {K : LabelKit} {R : KitRep K (FB C)} {G : Geo K} {V : Vocal R G} {A : Lab K}

variable [TangentAPI.{0, 0}] [ResidueKit.{0}] [Subsingleton (Eval C)] [BT.AptAPI.{0}]

variable (q : Studio V)
  {B D : FB C} {x y e : State G A}
  {a : Portrait (V.draw x) B} {b : Portrait (V.draw y) D}
  (w : Stand a b c)

namespace Stand
variable (p : Expense m u H k δ) {s : Sb (R.fiber.wire A)} {v : Stake G A}

include q p

lemma sealed (hs : s ≤ v.cut V) {l : ℝ}
    (hl : s = ⊥ ∨ SaleLow m u H v.dir x y c l ∧ toll v.tax
      (saleSlack m u / 2) (dist x y) k ≤ δ) :
    Sealed (w.offer H s) l (δ/k) := by
  rcases hl with rfl|⟨hl,price⟩
  · unfold Sealed
    simpa [offer,Portrait.patch,gap] using p.nn_div
  rcases le_total l 0 with h|h'
  · exact Sealed.free h p.nn_div
  rcases hl with h|h
  · exact Sealed.free h p.nn_div
  let d := min l H
  have hd : 0 ≤ d := le_min h' p.width
  have w0 : d + saleSlack m u / 2 ≤ v.fee x y - c := by
    unfold Stake.fee; dsimp only [d]; linarith [saleSlack_pos m u p.unit]
  refine (gap_anti_right (show spend d (w.showpiece H s) ≤ spend l ⊤ from ?_) _).trans
    ((w.pitch_low q hs p.width hd p.k_pos w0).trans
      (div_le_div_of_nonneg_right price p.k_pos.le))
  dsimp only [d]
  rcases le_total l H with h|h
  · rw [min_eq_left h]
    exact spend_mono _ le_top
  rw [min_eq_right h,spend_killed (killed_win ..)]
  exact bot_le

variable (r : Returns C)
include r

lemma rich (hs : s ≤ v.cut V) {hi mass : ℝ} (cap : rk s ≤ mass)
    (hh : H ≤ hi ∨ SaleHigh m u H v.dir x y c hi ∧ mass ≤ rk s ∧ toll v.tax
      (saleSlack m u / 2) (dist x y) k ≤ δ) :
    Exhibit H (w.offer H s) mass (max hi 0) (δ/k + δ*H) := by
  have cap' : thick (w.offer H s) ≤ mass :=
    (thick_push_le _ _).trans ((thick_patch ..).trans cap)
  have z : 0 ≤ max hi 0 := le_max_right _ _
  by_cases hcost : H ≤ hi
  · refine exhibit_of_pos z cap' (add_nonneg p.nn_div (mul_nonneg p.nn p.width))
      (fun h => (not_lt_of_ge (hcost.trans (le_max_left ..)) h).elim)
  obtain ⟨high,hfull,price⟩ := hh.resolve_left hcost
  have slack := saleSlack_pos m u p.unit
  rcases high.resolve_left hcost with hb | ⟨hd,e,live⟩
  · refine r.exhibit a w.left s _ p.width z p.nn cap' ?_ ?_
    · simpa [offer,gap,inf_eq_left.mpr (spend_le ..)] using p.nn_div
    have cut := v.avoid q a hs y c (saleSlack m u / 2) (by
      intro n hn
      linarith [hb n hn]) p.k_pos.le
    calc
      mass ≤ rk (a.face s) := by rwa [a.rk_face]
      _ = _ + rk (a.face s ⊓ ((res C).map w.left).ker) := ((len _).sb_push_add _ _).symm
      _ ≤ _ := add_le_add le_rfl
        ((rk_mono (inf_le_inf le_rfl w.left_ker)).trans (cut.trans price))
  · refine r.exhibit b w.right s _ p.width z p.nn cap' ?_ ?_
    · exact (w.pitch_high q hs p.width z p.k_pos
        (show v.fee x y - c + saleSlack m u / 2 ≤ _ from by unfold Stake.fee; linarith)).trans
        (div_le_div_of_nonneg_right price p.k_pos.le)
    refine hfull.trans ?_
    simpa [b.rk_face] using w.front q p.unit {()} (fun _ => s) (fun _ => v)
      (fun _ _ => hs) (fun _ _ => live) p.k_pos (fun _ _ => Or.inr price) p.tail

lemma win_gain {ι : Type} (I : Finset ι) (s : ι → Sb (R.fiber.wire A)) (v : ι → Stake G A)
    (cuts : ∀ i ∈ I, s i ≤ (v i).cut V)
    (live : ∀ i ∈ I, SaleLive m u (v i).dir x y e c)
    (price : ∀ i ∈ I, s i = ⊥ ∨ dist (v i).dir 0 ≤ 2 * m.peak ∧ toll (v i).tax
      (saleSlack m u / 2) (dist x y) k ≤ δ)
    {z R' : ℝ} (hz : 0 ≤ z) (hz' : z ≤ H)
    (t : ι → ℝ) (ht : ∀ i ∈ I, (v i).fee x y - c + saleSlack m u + z ≤ min (t i) H)
    (rdy : R' ≤ rk (I.sup fun i => b.face (s i))) :
    z * R' ≤
      gap (I.sup fun i => spend (H - t i) (a.patch H (s i))) (((win H).map w.left).ker) +
        I.card * (δ/k + δ*H) := by
  refine r.gain b w.right I s _ _ hz hz' p.nn ?_ (rdy.trans (w.front q p.unit I s v
    cuts live p.k_pos (fun i hi => (price i hi).imp_right And.right) p.tail))
  intro i hi
  rw [push_spend]
  change gap (spend _ (w.showpiece H (s i))) (spend _ (w.offer H (s i))) ≤ _
  rcases price i hi with us | ⟨len,vp⟩
  · simpa [us,showpiece,offer,Portrait.patch] using p.nn_div
  let d := (v i).fee x y - c + saleSlack m u
  have slack := saleSlack_pos m u p.unit
  have hd : 0 ≤ d := by
    dsimp only [d,Stake.fee]
    linarith [(live i hi).fee len]
  obtain ⟨hd1,hd2⟩ := le_min_iff.mp (show d + z ≤ _ from ht i hi)
  rw [show H - z = H - (d + z) + d by ring, spend_add (sub_nonneg.mpr hd2) hd]
  refine (gap_anti_right (spend_anti (sub_le_sub_left hd1 H) _) _).trans ?_
  exact ((tau _ _).gap_push ..).trans ((w.pitch_high q (cuts i hi) p.width hd p.k_pos
    (show (v i).fee x y - c + saleSlack m u / 2 ≤ d from by dsimp only [d]; linarith)).trans
      (div_le_div_of_nonneg_right vp p.k_pos.le))

end Stand
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
