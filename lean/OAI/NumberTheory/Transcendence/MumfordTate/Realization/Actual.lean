module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.TateSys
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.AdequacyDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PairGen
public import OAI.NumberTheory.Transcendence.MumfordTate.G.BaseDefs
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPSpec
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmHB

@[expose] public section

open AlgebraicGeometry
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.MumfordTate
open Cell Groups Deep Arith.Local

section

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {k : Type} [Field k] {s : k →+* ℂ}
  {X : Cell (SchFT k)} {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]

/-- Reading the system attached to cell cohomology in a pair of frames
(Betti ℚ-basis, de Rham k-basis). -/
structure ActualCell (pp : PP) (hs : LandsIn s K) (r : X.Frames s i n) : Prop where
  geometric : Geometric pp K (r.sys pp K)
  /-- Complex comparison (inverse of P) on the frames. -/
  comparison :
    FormsBasis ℂ r.bc ∧
    FormsBasis ℂ (fun j => X.period s i (r.d j)) ∧
    Expresses ((r.sys pp K).P⁻¹).val
      (fun j => X.period s i (r.d j)) r.bc
  /-- Weight filtration over ℚ. -/
  weight (w) :
    (r.sys pp K).W RI.hod w = vecSpan (algebraMap ℚ ℂ)
      ((X.W s ℚ i w).comap r.b.equivFun.symm.toLinearMap)
  /-- Hodge filtrations. -/
  filtration (a) :
    (r.sys pp K).F RI.hod a = (X.F s i a).comap r.B ∧
    (r.sys pp K).FdR RI.hod a = vecSpan s
      ((X.FD i a).comap r.d.equivFun.symm.toLinearMap)
  /-- Galois action via comparison with étale cohomology on the
  geometric fiber over qbar. -/
  action (p : Nat.Primes) (σ : GK K) :
    let h := hs.mono (nf_le_qbar K)
    let b := fun j => X.geomEtLift h p i (r.b j)
    FormsBasis ℚ_[p] b ∧
    ∃ e : ∀ a, σ.val (h.lift a) = h.lift a,
      Expresses ((r.sys pp K).rhoAdic p σ).val
        (fun j => (X.geomAlong σ.val e).pullET p i (b j)) b
  /-- Fontaine comparison on scalar extensions of these frames
  (de Rham by pull; Betti by étale comparison as above then pull). -/
  padic (p : Nat.Primes) (ι : qbar →+* Qpbar p) :
    let h := hs.mono (nf_le_qbar K)
    let Y := X.bch (Sp.map h.lift)
    let f := X.bc (Sp.map h.lift)
    let Z := Y.bch (Sp.map ι)
    let g := Y.bc (Sp.map ι)
    let d := fun j => g.pullD i (f.pullD i (r.d j))
    let b := fun j => g.pullET p i (X.geomEtLift h p i (r.b j))
    FormsBasis (Qpbar p) d ∧ FormsBasis ℚ_[p] b ∧
    Expresses (((r.sys pp K).ppD p ι)⁻¹).val
      (fun j => pp.full p Z i (d j)) (fun j => 1 ⊗ₜ[ℚ_[p]] b j)
  /-- Conjugate geometry (i.e., replace s by σs) gives matched conjugate
  systems, with transports given by Galois. -/
  conjugate (σ : GalC) {L : IntermediateField ℚ ℂ} [NumberField L]
    {t : k →+* ℂ} (ht : LandsIn t L) (r' : X.Frames t i n)
    (h : σ.toRingHom.comp s = t) (hd : r.d = r'.d) :
    SysConjugate (Geometric pp) σ (r.sys pp K) (r'.sys pp L)
      (fun p => X.etTransC p (galCRes σ) r.b r'.b) ∧
    ∀ p : Nat.Primes,
      let g := hs.mono (nf_le_qbar K)
      let g' := ht.mono (nf_le_qbar L)
      let b := fun j => X.geomEtLift g p i (r.b j)
      let b' := fun j => X.geomEtLift g' p i (r'.b j)
      ∃ e : ∀ a, galCRes σ (g.lift a) = g'.lift a,
        Expresses (X.etTrans p (galCRes σ) r.b r'.b).val
          (fun j => (X.geomAlong (galCRes σ) e).pullET p i (b j)) b'

end

/-- Applicability and corroborations for the comparison theorem.

Together with closure (definition of geometric systems), this gives
applicability to the spaces of §G.1: start with any algebraic pairs
(all degrees) and Tate, take tensor operations and compatible
subquotients. And conversely the whole class consists already of
subquotients of Tate twists of individual pairs.
-/
structure ActualSystems (pp : PP) : Prop where
  frames : Frames.Existence
  cell {K : IntermediateField ℚ ℂ} [NumberField K]
    {k : Type} [Field k] {s : k →+* ℂ} (hs : LandsIn s K)
    {X : Cell (SchFT k)} {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]
    (r : X.Frames s i n) :
    ActualCell pp hs r
  natural (K : IntermediateField ℚ ℂ) [NumberField K] :
    (sysRule pp K).Natural
  /-- The Tate system in actual geometry (loop and dlog convention). -/
  gm {K : IntermediateField ℚ ℂ} [NumberField K]
    {k : Type} [Field k] {s : k →+* ℂ} (hs : LandsIn s K) :
    ∃ r : (single (Gm k)).Frames s 1 Unit,
      r.b = Gm.hbBasis (Sp.pt s) ℚ ∧ r.d () = Gm.dlogD k ∧
      (r.sys pp K).dual = tateSys.base bot_le
  /-- Geometric systems really encode realization data. -/
  realizations : AllSys (Geometric pp) (fun _ _ _ _ _ X => X.IsDeRham)
  adequacy : RSys.AdequacyTheorem
  generated (K : IntermediateField ℚ ℂ) [NumberField K] :
    (sysRule pp K).PairGen.Generate = Geometric pp K
  pair {K : IntermediateField ℚ ℂ} [NumberField K]
    {n : Type} [DecidableEq n] [Fintype n]
    (X : Sys K n) :
    Geometric pp K X ↔ ∃ (m : FI) (Y : Sys K m) (a : ℤ),
      (sysRule pp K).PairGen Y ∧
      X.Subquotient (Y.tateTwist (tateSys.base bot_le) a)

def ActualSystems.Theorem : Prop :=
  ∀ (pp : PP) [pp.Spec], ActualSystems pp

end OAI.NumberTheory.Transcendence.MumfordTate
