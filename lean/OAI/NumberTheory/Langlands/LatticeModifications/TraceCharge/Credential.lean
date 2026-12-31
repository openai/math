module

public import OAI.NumberTheory.Langlands.ChargePull
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Poster
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Slits
import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.WideProof

/-! # Credentials for trace measurement -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission _root_.CategoryTheory DG
set_option autoImplicit false

lemma Calm.pull {A B : DGCat.{0}} [Stable A] [Stable B] (f : A ⟶ B)
    {q : B.Obj → ℂ} (h : Calm (C := B.triCat) q) : Calm (C := A.triCat) (f.pull q) := by
  intro X
  obtain ⟨_,h⟩ := h (f.obj X)
  exact ⟨_,fun {_ _} a b => h (a.map f.exact) (b.map f.exact)⟩

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}
  [Serre.Available.{0}]
  (D : Daylight S) (r : Reservoir)
  (s : Siting W)
  [ChowBM s.roster.k] [Biv (Space s.roster.k)]
  [Good (pt s.roster.k)] [AG.Orientation s.roster.k]
  [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
  [ChainOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [TileOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E]
  [WTProgram s.roster] [ChartChow s.roster.k]
  (K : Set S.clock.Color)
  {I : Type} (z : Union.Foyer s.P I)
  (mode : Seal.Mode) (salary : (z.V mode).C.Obj → ℂ)
  (C : Canvas (s.P.l.setting Unit)) (α : State s.g C)

/-- Sufficient single-plaque credentials for trace measurement. -/
structure Credential : Prop where
  takes : z.Takes (c := mode) salary
  calm : Calm (C := (z.V mode).C.triCat) salary
  bonus {Q} {t : Locker.Request Q} {v o}
    (pay : paidAt D r s z.G K t v o)
    {x : z.seed} (hx : Oriel.Ordinary x)
    {y} (hy : 0 ≤ y) :
    z.bonus mode x o y salary =
      priceCode (mid S) y * note t v C α

variable {D r s K z mode salary C α}

lemma Credential.poster (h : Credential D r s K z mode salary C α)
    (stage : Staged D r s K z) (up : mode.up) :
    Poster D r s K z mode salary (fun vol => (z.H / vol) • salary) C α := by
  refine ⟨h.takes, ?_⟩
  intro ι _ Q t v o paid x x' hx hx' same y hy δ hd _ _ _ _ hf hg vol
  have slit := slit_price (stage.quest t paid) up h.takes h.calm hx hx' same hy hd hf hg
  refine cancel_slit _ vol hd.1 _ _ _ _ (slit.trans ?_)
  rw [Finset.mul_sum (a := priceCode _ _)]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => h.bonus (paid.paid i) hx hy)

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
