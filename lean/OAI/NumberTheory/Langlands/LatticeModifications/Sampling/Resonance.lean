module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SamplingResonance
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.ResonanceProof
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SamplerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.AuditClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.SalinityClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.PatencyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Quays.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosurePlateau
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FirmProof
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.CompatibleRoot
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.ChinookClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand

/-! # Sampling theorem -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Wall
open scoped AG.Concrete Concrete

public theorem resonance
    {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level] {T : Trait S}
    {F : FieldOver R.toGround} {D : Setting R}
    {M : Model O T} (r : Reading D O) (N : Precision S)
    {d : ℕ} {s : M.deck.special.gd.Pixel} (H : Hasse s d)
    (Z : Set (M.deck.space F.ring))
    (setup : CutSetup r N H Z) :
    ∃ k : Ledger H r, Resonance N Z k := by
  obtain ⟨Z',tube,use'⟩ := clings_reframe setup.valid setup.loose setup.tube
  obtain ⟨k,h⟩ := harvestSampler r N H Z' { setup with tube }
  obtain ⟨v,s,m,d,p⟩ := setup.salty
  refine ⟨k, resonate (model_audit setup.valid setup.dim k) ⟨v,s,d⟩ m p (Salt.waves _) h ?_⟩
  intro C ct tune a b u ok
  apply Quays.traditional_potential setup.valid setup.loose tune setup.rings
  refine { ok.tests with location := fun f l => ?_ }
  obtain ⟨g,e,hg⟩ := ok.location _ l
  exact use' ct tune a f g e.symm hg

open AG Space

/-- Initial dimension bound for reading `Hasse.Proper`. -/
public theorem initialDimension
    {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level] {T : Trait S}
    {M : Model O T} (s : M.deck.special.gd.Pixel) (h : M.Valid) :
    DimLE s.space (S.overhead O.level + Nat.card S.Rung) := by
  have := chartDim R.k
  have := R.meadowQPTheorem
  have := landAPI S
  have vd := (plateauAPI R).deck h
  have f := vd.firm (d := Nat.card S.Rung) (by simp)
  apply (f.sp.red s.closed.isLocallyClosed).dimLE_immersion f.sp
    (ChartDimAPI.closed_immersion (f.sp.red_closed s.closed))
  rw [← O.count_eq]
  have := f.sp.quasiSober
  exact f.pure_sp.dim_le

/-- Reframing a trial or any other site gives the same marked reduction
up to the actor relation. -/
public theorem same_reduction
    {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}
    {F : FieldOver R.toGround} {D : Setting R}
    {M : Model O T} {r : Reading D O} {N : Precision S} {C : Scene S F}
    (valid : M.Valid) (loose : M.Loose N)
    (ct : M.deck.Activation r C) (tuned : Tuned ct N) (d : D.Stone)
    {f g : C.Framed} (e : f.strings = g.strings) :
    ∃ a h, (ct.root d f 0).act a h = ct.root d g 0 := by
  obtain ⟨_,_,ok⟩ := Model.modeling valid loose
  exact (ok ct tuned).1.common World.plain_valid d (x := g.strings) e.symm rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
