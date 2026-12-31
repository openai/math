module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Salary
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Zone
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.BountyTrusted

/-!
# Salary bound from service
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice

open Wall AG AG.Space Lab Filter

variable {R : Roster} {S : Shape R}
    [R.Valid] [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
    [PostmarkAPI R.p R.k R.n R.E] [ProperCancel (Space R.k)] [ChowPointAPI R.k]
    [MarkActionLaws R.p R.k R.n R.E] [MarkProper R.p R.k R.n R.E]
    [WTProgram R] [WTInjectAPI R]
    {A : Ordnance S} {σ : Type} [Finite σ]
    {d : Dial S σ} {μ : (A.alcove d).Stamp}
    {f : Creator S}
    {m : Brocade S} {c : m.Seal A.D} {n : ℕ+} {p : Regalia S.Panel}
    {u : S.Panel → σ → ℝ}
    (service : Serves m c n p u (f.price A d))
    (a : A.WTReady) (arm : A.Armed) (v : d.Valid)


variable {T : Tariff} {y : σ → ℝ} {t : RateTag} {b : ℝ}
    (cheap : ∀ g : A.Award d, g.Valid n → g.Star p u →
      ∀ U, m.Prices c n U g.X g.fee → g.Cheap t b y)

include service a arm v cheap

theorem Serves.norm_price (hμ : (A.alcove d).Trusted μ)
    {M : ℝ} (aff : Shelf.Stamp.Affords μ T y M) (w : A.D.plaques.weights) :
    ‖f.price A d μ w‖ ≤ 4 * T.bill t b * ‖w‖ * M := by
  let := a.unary
  have : Nonempty A.Rig := ⟨(arm.upper_many (ι := Empty) Empty.elim).choose⟩
  have : IsDirectedOrder A.Rig := ⟨arm.upper⟩
  rw [mul_right_comm, mul_assoc 4 (T.bill t b) M]
  apply norm_cost a v hμ
  intro U coin small
  obtain ⟨X,g,h⟩ := (service ⟨U,coin,small⟩).exists
  apply (congrArg norm (h.redeem hμ).symm).trans_le
  apply aff.bound h.valid.active
  rw [Counter.dir_old_vec]
  exact cheap _ h.valid h.star _ h.price

theorem Serves.salary_funds {V : Venue (orthant σ)}
    {B : (A.alcove d).Bounty V}
    (staff : V.Staffed) (pays : B.Pays T)
    (hy : (orthant σ).NN y) (w : A.D.plaques.weights) :
    V.Funds (ic y) (4 * T.bill t b * ‖w‖) (f.salary B w) :=
  fun X => service.norm_price a arm v cheap (pays.trusted X staff)
    (pays.affords X staff hy) w

end OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
