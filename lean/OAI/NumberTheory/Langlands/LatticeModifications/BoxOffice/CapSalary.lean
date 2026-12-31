module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Caps
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Serves.PayScale
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTBasicAPI.BasicAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.IncomeFunds

/-!
# Salary budget from cheap award service
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
open Wall AG AG.Space Lab

variable {R : Roster} {S : Shape R}
    [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
    [MarkActionLaws R.p R.k R.n R.E]
    [WTProgram R] [WTBasicAPI R]
    {A : Ordnance S} {σ : Type} [Finite σ]
    {d : Dial S σ} {f : Creator S}
    (a : A.WTReady) (v : d.Valid)
    {V : Venue (orthant σ)}
    {B : (A.alcove d).Bounty V} {T}
    (staff : V.Staffed) (pays : B.Pays T)

include a v staff pays

theorem salary_isCharge (w) :
    IsCharge (C := V.C.triCat) (f.salary B w) := by
  intro X Y Z t
  change B.price f.i f.j f.make Y w = B.price _ _ _ X w + B.price _ _ _ Z w
  rw [B.price_apply, B.price_apply, B.price_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ =>
    pays.income_isCharge (WTBasicAPI.state A a _ v _ _ e) _ staff t

variable [R.Valid] [PostmarkAPI R.p R.k R.n R.E] [ProperCancel (Space R.k)]
    [ChowPointAPI R.k] [MarkProper R.p R.k R.n R.E] [WTInjectAPI R]

theorem Serves.salary_caps
    (arm : A.Armed)
    {m : Brocade S} {c : m.Seal A.D} {n : ℕ+} {p : Regalia S.Panel}
    {u : S.Panel → σ → ℝ}
    (service : Serves m c n p u (f.price A d))
    {t : RateTag} {b : ℝ}
    (cheap : ∀ g : A.Award d, g.Valid n → g.Star p u →
      ∀ U, m.Prices c n U g.X g.fee → g.Cheap t b 1)
    {C : ℝ} (budget : 4 * T.bill t b ≤ C) :
    V.Caps t.j C (f.salary B) where
  isCharge := salary_isCharge a v staff pays
  funds {y r} rp hy w := by
    have nn : (orthant σ).NN y :=
      orthant_nn.mpr (fun k => rp.le.trans (hy k))
    have le : (orthant σ).Le (r • 1) y := by
      exact orthant_nn.mpr (fun k => sub_nonneg.mpr <|
        show r * 1 ≤ y k by rw [mul_one]; exact hy k)
    have cheap' (g : A.Award d) (ok : g.Valid n) (star : g.Star p u) U
        (price : m.Prices c n U g.X g.fee) : g.Cheap t (r*b) y := by
      have hi := Direction.Cheap.smul (cheap _ ok star U price) rp
      rw [← map_smul] at hi
      apply hi.mono
      rw [← g.Q.dir_old_vec]
      exact ok.active.healthy.valid.safe.le le
    intro X
    apply (service.salary_funds a arm v cheap' staff pays nn w X).trans
    refine mul_le_mul_of_nonneg_right ?_ (pays.affords X staff nn).nonneg
    rw [T.bill_mul, ← mul_div_assoc, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right budget (norm_nonneg _)) (pow_nonneg rp.le _)

end OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
