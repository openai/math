/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Freeze.PassageFare
public import OAI.NumberTheory.RankCircuits.Pas.Close.Wheel
public import OAI.NumberTheory.RankCircuits.Freeze.Cargo

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
set_option synthInstance.maxSize 4096
namespace Assembly.Cab
variable [PlaceAPI]
open Shore
variable {z : Archive} {s : Slot} {p : HPrime} {q r : HParam}
variable {m e : ℕˢ} {t : ℤˢ}
local notation "Axis" n:max => HP z.Spect (HFin n)

local notation "cost" => Q 10000000
local notation "unitCost" => Q 9000000
local notation "width" => widthBill (turnRate m)


omit [PlaceAPI] in
private lemma shift_cost (x : Axis m) (hm : Range m) (ht : Turn t) :
    z.main.ht (z.hawser.map (hpShift x (iconst _ t))) ≤ width := by
  let u := hlog (cost ^ (6:ℕ))
  have e : hexp u = cost ^ (6:ℕ) := by
    have p : 0 < cost ^ (6:ℕ) := by trop only
    unfold u; standardize with p; exact Real.exp_log p
  have k := zHt_hpShift x (iconst _ t) (u:=u)
  have a : u = 6 * hlog cost := by unfold u; standardize; rw [Real.log_pow]
  specialize k (by trop only [a]) (fun _ => by rw [iconst_apply]; trop only [ht,hm,e])
  apply (z.hawser.ht _).trans
  rw [z.main_n,pencilWidthN_cast,widthBill,turnRate,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (k.trans
    (mul_le_mul_of_nonneg_left (by trop only [a]) (by trop only))) (by trop only)


private lemma fuel (F : Cab z) (hs : s.Good gS) {k : Steps z}
    (hk : ∀ i, (k i:ℝˢ) ≼ₐ[Q 5000000] shearBase) :
    z.main.Freight s (F.torch.gun s k).hom unitCost := by
  have g := F.torch.rock_signal (k:=k) (r:=Q 8000000) (fun i => by
    rw [Torch.stub_formula]
    trop only [hk i])
  exact (g.freight F.torch (by trop only [hs]) (by trop only)).relax (by trop only [hs,ash_small z])


abbrev Billed {s : Slot} (m : ℕˢ) (f : (z.main.X s).Aut) (c) :=
  (z.main.slot s 0 z.fixture.base).Budget z.main.u
    (z.main.slot s (widthBill (turnRate m)) z.fixture.base) f.hom c


omit [PlaceAPI] in
private lemma width_mod (z : Archive) (hm : Range m) :
    z.main.u.Mod width := by trop

variable (F : Cab z) (hs : s.Good gS) (hm : Range m) (x : HP z.Spect (HFin m))
local notation "G" => F.torch.gun s
include hs hm

private lemma wheel_bill (ht : Turn t) :
    Billed m (Board.wheel (z.helm s) G x (back _ t)) ((unitCost + 0) + unitCost) := by
  have n := F.fuel hs (k:=drive • hpNode x) fun i => by
    have b : 0 ≤ (hpNode x i:ℝˢ) ∧ (hpNode x i:ℝˢ) < m := by
      standardize; push_cast; exact ⟨by positivity,by exact_mod_cast (x.get i).isLt⟩
    rw [show ((drive • hpNode x) i : ℝˢ) = drive * (hpNode x i:ℝˢ) by standardize; simp]
    trop only [b,hm]
  have old := z.fixture.worn_base
  have shift : Billed m ((z.helm s).shift x (iconst _ t)) 0 := by
    unfold Billed
    rw [(z.cold_fueled (by trop only [hs])).shift_seat (.const hm.vol x ht.size),
      z.helm_seat]
    exact z.main.slot_ver (by trop only [hs]) (by trop only) (width_mod z hm)
      old old (z.hawser.ok _)
      (by rw [zero_add]; exact AlmostLE.of_le (shift_cost x hm ht))
      (fun _ _ => z.hawser.flies ..)
  unfold Billed
  rw [Board.wheel_eq,back,neg_neg,mul_assoc]
  exact (n.inverse.raw (width_mod z hm) old).comp (shift.comp (n.raw (by trop only) old))


lemma furl_bill (ht : Turn t) :
    Billed m (F.furl s x t) cost ∧ Billed m (F.furl s x t)⁻¹ cost := by
  have g := F.fuel hs (k:=drive • back _ t) fun i => by
    rw [show ((drive • back _ t) i:ℝˢ) = -(drive * (t:ℝˢ)) by standardize; simp]
    trop only [ht]
  have old := z.fixture.worn_base
  rw [furl,Torch.roll,Board.move_eq,mul_inv_rev]
  refine ⟨((g.raw (width_mod z hm) old).comp (F.wheel_bill hs hm x ht)).relax (by trop only), ?_⟩
  rw [← (z.cold_fueled (by trop only [hs])).wheel_neg G (ht.ready x hm.vol),
      show -back z.Spect t = back z.Spect (-t) by standardize; rfl]
  have n : Turn (-t) := by unfold Pas.Turn; push_cast; trop only [ht]
  exact ((F.wheel_bill hs hm x n).comp (g.inverse.raw (by trop only) old)).relax (by trop only)
