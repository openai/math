module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Trial.Receipts
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Balance
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Register
import OAI.NumberTheory.Langlands.LatticeModifications.FleetRank

/-!
# Issue receipts and track the assay, via Duration comparison mechanism
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open ArithmeticIntersections Arith Duration EN

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [Coherent B.R] (f : Festival B T R)

namespace Trial

variable (a : Trial w) (t : w.Tree) {τ : a.Times}

variable [GenericKit.{0}] [VelocityKit.{0}] [SlopeTensor B.R] [NeutralTensor B.R]
  [(B.prime p).Central] [BT.AptAPI.{0}] [B.R.Complete] [f.lift.Sound]

theorem accurate (dur : a.Lengthy τ)
    (clear : ∀ b, Clear (a.r b) (w.badges b) a.U)
    (conv : ∀ e : EncoreSeat (B.prime p), (FB.system e.C).Convolution)
    (rec' : f.Recorded p) (hd : f.Ready p) (fb : (f.fleet p).Feedback) :
    a.Accurate f t τ := by
  suffices h : a.Receipts f τ from h.accurate t
    (fun e => (hd.member _ e.actual).toValid.rankLaw) conv
  refine ⟨fun b i => bid (a.r b) (w.badges b) i (lowB (a.r b) i),
    fun b i => bid (a.r b) (w.badges b) i (highB (a.r b) a.W (τ b) i),
    fun b => bid_low _ _ (a.valid_r b), fun b => bid_high _ _ (a.valid_r b) (dur b), ?_⟩
  intro n b
  have val := a.valid_r b
  filter_upwards [eventual_margin _ _ val, (dur b).ample,
    playback _ _ _ val (clear b) rec' n 64, loud _ _ _ val (clear b) fb n]
    with i margin time play loud x hx e
  have ok := hx b
  have taut := loud _ ok e
  refine ⟨taut, pays_rectangle f e _ _ (conv e) hd (τ b) i _
    (a.positive _) le_rfl time taut (fun j => ⟨play _ ok j _ ?_, margin j⟩)⟩
  exact (a.positive i).le.trans (time j.1 j.1.2)

end Trial
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
