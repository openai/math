module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Seawater
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.HarvestSampler
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tiler
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Firm
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.License
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Selection
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.PatencyProof
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SamplerProof
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.AccessClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.ChinookClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand

/-! # Patency -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AG Space Wall

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
    {d : ℕ} {D : Setting R} {r : Reading D O}

public theorem patency {σ : Type} {Y : Deck O σ} {s : Y.special.gd.Pixel} {H : Hasse s d}
    (v : Y.Firm d) (sel : Y.Selects s)
    (h : H.Proper (S.overhead O.level)) (w : H.Welcoming) (rings : Rings r H.line) :
    Patency r H := by
  have := accessAPI R
  have := chartDim R.k
  exact patencyProof v sel h w rings

public theorem CutSetup.salty {T : Trait S} {F : FieldOver R.toGround} {M : Model O T}
    {N : Precision S} {s : M.deck.special.gd.Pixel} {H : Hasse s d}
    {Z : Set (M.deck.space F.ring)}
    (u : CutSetup r N H Z) :
    M.deck.Valid ∧ M.deck.Selects s ∧ StillCenter s ∧ d = Nat.card S.Rung + Nat.card Empty ∧
      Patency r H := by
  have := R.meadowQPTheorem
  have := landAPI S
  have := chartDim R.k
  obtain ⟨_,v,-⟩ := Model.modeling u.valid u.loose
  have sel := u.selects v
  have dim : d = Nat.card S.Rung + Nat.card Empty := by simp [u.dim]
  exact ⟨v,sel,fun _ _ i => i.elim,dim,
    patency (v.firm dim) sel u.cuts (u.vanishing.welcome u.level) u.rings⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
