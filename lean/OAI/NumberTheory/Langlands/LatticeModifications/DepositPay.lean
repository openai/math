module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.PayAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth.BerthWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Office.RadiusOffice

/-! # Vesting a row -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Backlight

open PIT Teller Emission Supply Wall

variable [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R} {F : Face} {Q : Counter S F}
    {x : Years K T} {U : UFrame I} {m : T.Records}
    {p : x.Wide} {D : Deposit (m.station U F) (x.wide p m) Q}
    {n : ℕ} {δ : ℝ} (h : D.Backlight n δ)

set_option backward.isDefEq.lazyProjDelta false

include h in
lemma glows (z : Q.dir.desk.top ≠ 0) :
    D.berth.B.Glows (D.berth.bill Q.dir.desk.top) δ := by
  let a := Q.costs.scalar
  let c := D.sun D.price.depth
  have e : D.teller.emits a.val c false := by
    exact ⟨1,zero_lt_one,fun eq => (z (Subtype.ext eq)).elim,
      by rw [one_smul],by rw [NNRat.cast_one,one_mul],by simp⟩
  refine ⟨a.property,c,false,?_,?_,?_⟩
  · exact Filter.Eventually.of_forall (fun _ _ _ _ => trivial)
  · change c.Emits _ D.layer.toOrders a.val false
    constructor
    · intro q g
      apply (motion_iff ..).mpr
      exact .inr (.inr (.ray _ _ _ _ e g))
    · simp
  · exact Office.visible (o := D.office) h.sight h.visible h.nonneg

variable {j : ℕ} {y : (x.scene U F m).seed.Obj} (w : x.sheaf U F m j y)

include w in
lemma window (D : Deposit (m.station U F) (x.wide p m) Q) :
    D.berth.Window (D.door.obj y) j j :=
  ⟨rfl,fun _ => rfl,rfl,w.narrow,w.light⟩

open Probe

variable [CanvasLaw] [CastLaw] [DrawShadowAPI]
    [Test.TariffLaw] [FundingAPI] [GlimmerAPI] [Test.PushLaw] [Test.QuotedFundingAPI]
    [BerthLaw] [DepositLaw]

include h w

theorem vested {R₁ b K₁} (r₀ : 0 ≤ R₁) (b₀ : 0 ≤ b)
    (reserve : Reserve (m.station U F) (x.machine m) R₁ b)
    (e : Q.Escrow Q.dir.cone.base n j R₁ (b*j) K₁)
    (k : 0 ≤ K₁) :
    D.passbook.till.Vested (D.passbook.seed.obj y) K₁ δ := by
  obtain ⟨_,_,u,rfl⟩ := h.fits
  have o := u.served.on_
  let a := o.feasible
  have bank : D.berth.B.Bank R₁ b :=
    ⟨r₀,b₀,reserve,Office.sight (o := D.office) h.sight⟩
  have steady := Berth.steady o (window w D) Q.dir.cone.base_mem bank (Nat.cast_nonneg _) e a
  erw [passbook,D.berth.passbook_eq _ _ a]
  change (D.berth.till a).Vested (D.berth.seed.obj (D.door.obj y)) K₁ δ
  refine ⟨steady.band,steady.mass,?_⟩
  by_cases z : Q.dir.desk.top = 0
  · have law := (o.serving.valid u.served.paid a).law
    have := law.zero (D.berth.seed.obj (D.door.obj y))
    erw [Till.loss,z,Price.cost_isIso]
    exact mul_nonneg k h.nonneg
  · exact steady.cost h.nonneg (h.glows z)

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Backlight

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter

open PIT Probe Teller

theorem PayAPI.proved
    [CanvasLaw] [CastLaw] [DrawShadowAPI]
    [Test.TariffLaw] [FundingAPI] [GlimmerAPI] [Test.PushLaw] [Test.QuotedFundingAPI]
    [BerthLaw] [DepositLaw] [EscrowAPI] :
    PayAPI where
  pay {R S F Q} q n j := by
    obtain ⟨r,r₀,s⟩ := EscrowAPI.escrow q Q.dir.cone.base_mem n j
    refine ⟨r,r₀,fun b b₀ => ?_⟩
    obtain ⟨k,k₀,e⟩ := s (b*j)
    use k
    rintro _ _ _ _ _ _ _ _ _ _ ⟨_,_,h,rfl⟩ reserve y w
    exact h.vested w r₀ b₀ reserve e k₀.le

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
