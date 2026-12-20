/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Tunnel.Tariff
public import OAI.NumberTheory.RankCircuits.VF.Rebate
public import OAI.NumberTheory.RankCircuits.VF.Sideways
public import OAI.NumberTheory.RankCircuits.WFlags.Degree

public import OAI.NumberTheory.RankCircuits.VF.RichRegion

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Tunnel
open NSA Growth Igneous Square HX VF ScaleSeq
set_option synthInstance.maxSize 4096

private theorem we_eq {G m g : Scale} (l : g ≤ m) (r : m ≤ G)
    {x y : G.R} (h : x =ₐ[G.res m.v] y) :
    x =ₐ[G.res g.v] y := by rtrop

private theorem we_le {G m g : Scale} (l : g ≤ m) (r : m ≤ G)
    {x y : G.R} (h : x ≤ₐ[G.res m.v] y) :
    x ≤ₐ[G.res g.v] y := by rtrop

variable {z : Archive} {a : Flank} (r : Region z a)


private theorem we_neg_ratio {G m g : Scale} (l : g ≤ m) (r : m ≤ G)
    {x y k : G.R} (n : 0 < k) (i : m.Mod k.val⁻¹)
    (h : x ≤ₐ[G.res m.v] y) :
    -y / k ≤ₐ[G.res g.v] -x / k := by
  apply we_le l r
  simp only [div_eq_mul_inv]
  refine AlmostLE.mul_right_nonneg (by trop) (by trop) ?_
  rtrop

variable [PlaceAPI] [SQ.Passage]

theorem stand : r.bar.Good := by
  have p : gS ≤ z.vf.roof.h := by trop
  have q : z.vf.roof.h ≤ z.main.G := by trop
  have u := r.base_pin.2.1.mono (show pin ≤ z.vf.roof.h by trop)
  constructor
  · exact Fact.out
  · exact we_eq gS_brisk.le (brisk_G z) r.expense_top
  · change r.expense ⊥ =ₐ[_] 0; rw [r.expense_bot]; trop
  · exact fun _ => we_le gS_brisk.le (brisk_G z) (r.expense_nonneg _)
  · intro X Y x y
    simp only [Region.bar_charge,Region.charge,← add_div,← neg_add]
    exact we_neg_ratio p q r.base_pos u (r.body.dg_sort (x.up p) (y.up p))
  · intro X Y x y
    simp only [Region.bar_charge,Region.charge,← add_div,← neg_add]
    exact we_neg_ratio p q r.base_pos u (r.body.dg_add (x.up p) (y.up p))
  · exact ⟨brisk,gS_brisk,brisk_G z,fun _ _ x y =>
      we_eq gS_brisk.le (brisk_G z) (Region.Brisk.leak (r:=r) x y)⟩

theorem stood : Rails where
  wealth z := Station.warm z.main
  ready {z} {a} {I} r hr :=
    ⟨by rich, by rich, by rich,
      fun _ _ _ _ hx => Region.rich_send (by rich) hx,
      fun _ _ _ _ hx => Region.penalty_expense (by rich) hx⟩
  good r := stand r
  cheap r _ _ e k := r.expense_vertical (by trop) k e

end OAI.NumberTheory.RankCircuits.Tunnel
