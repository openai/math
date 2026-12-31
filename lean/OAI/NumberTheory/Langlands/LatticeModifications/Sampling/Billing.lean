module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Ledger
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Billow
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Twin
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.License

/-! # Calibrated bulbs at cut roots -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall Shape _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
         {σ : Type} {Y : Deck O σ} {s : Y.special.gd.Pixel}
         {D : Setting R}
         {d : ℕ} {H : Hasse s d}

structure Stem (H : Hasse s d) where
  e : Fin d ≃ S.Rung ⊕ σ
  root : RootPt Y.special R.home
  endPt : point root.pt ⊥ ∈ (H.step d).set
  face : Face H
  site : face.A ⟶ R.home
  here : face.point site = Y.spIncl.app root.pt
  mast : billow (root.badge.low O.level) face.A
  align : (billowAtlas (root.badge.low O.level)).app mast = (Y.map ≫ O.base).app face.x

def Stem.raw (p : Stem H) : Bulb.Raw R.toGround (S.Wing O.level) (Fin d) where
  R := p.face.A
  t := Y.timeSec.eval p.face.x
  w i := core.proj R.p _ ((squall (p.root.badge.low O.level)).app p.mast i)
  z i := core.proj R.p _ (Sum.elim p.mast.1 (Y.vec.app p.face.x) (p.e i))
  S := p.face.wire.val
  x := p.site.hom
  sel := ptMap (ofPoint p.face.x) ⁻¹' (ptMap Y.spIncl '' s.set)

structure Lantern (H : Hasse s d) extends Stem H where
  relay : Bulb.Relay toStem.raw
  works : relay.Works
  isolated (p : PrimeSpectrum toStem.face.A)
      (hp : ∀ a ∈ p.asIdeal, toStem.site a = 0)
      (ht : toStem.raw.t ∈ p.asIdeal)
      (hw : ∀ i, toStem.raw.w i ∈ p.asIdeal)
      (hs : ∀ i, toStem.raw.S i ∈ p.asIdeal) :
    ∀ a, toStem.site a = 0 → a ∈ p.asIdeal

def Lantern.credit (l : Lantern H) : ℝ :=
  l.relay.cost / (l.relay.q : ℝ)^d

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
         [Good (pt R.k)] [ChartChow R.k]

structure Registry (H : Hasse s d) (r : Reading D O) extends Ledger H r where
  lamp : ribbon.I → Lantern H
  issue i : IsTicket r (ticket i) (lamp i).root
  fee i : (mult i : ℝ) = (lamp i).credit
  meets (x : RootPt Y.special R.home) : point x.pt ⊥ ∈ (H.step d).set →
    ∃ i, ∃ j : R.JAll, ∃ a h, j • (lamp i).root = x.act a h

variable (R) in
class BillingAPI : Prop where
  supply {S : Shape R} {O : Layer S} [NeZero O.level] {D : Setting R} (r : Reading D O)
    {σ : Type} [Finite σ] {Y : Deck O σ} {s : Y.special.gd.Pixel} {d : ℕ}
    {H : Hasse s d} :
    S.Altitude O.level → Y.Valid → Y.Selects s → StillCenter s →
    d = Nat.card S.Rung + Nat.card σ →
    H.Proper (S.overhead O.level) → Nonempty (Registry H r)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
