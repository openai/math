module

public import OAI.NumberTheory.Transcendence.Geo.SA.BettiScheme
import OAI.NumberTheory.Transcendence.Geo.SA.FrameDual
import OAI.NumberTheory.Transcendence.Geo.SA.BettiComputeStep

/-! # Adequacy of the dual-cycle basis format

The identification proceeds in stages:

* The DNF simplex-graph task is exactly a raw effective
  semialgebraic description (on the product of simplex and name
  variables). Thus we can convert in either direction between
  these DNFs and simplex representatives in the internal algorithms.
* This extends termwise and hence to sparse sums (chains).
* The cycle descriptions of coordinates let us compute the
  functionals by evaluation. Conversely, given functionals we
  can compute dual-cycle descriptions by `FrameDual`.
* Thus we can also read and write basis data. For reading from
  coordinates we need to find basis vectors, possible since
  cohomology classes are enumerable by the Betti computation.

In particular the dual-cycle format genuinely suffices, and such
finite descriptions can be produced algorithmically.
-/

namespace OAI.NumberTheory.Transcendence.Effective
open CategoryTheory AlgebraicGeometry Geo Betti
open scoped BettiEff

namespace BasisFormat

variable [AnSA]

omit [AnSA] in
lemma simplexFormula_eq {R : Type} [CommRing R] {s : (Sp R).pt ℂ}
    {X : SchFT R} [AGFrame X] {q : ℕ}
    (σ : C(simplex q, X.pt s)) :
    simplexFormula σ =
      eraw (fun z : simplex q × (AGFrame.Vars X → ℂ) => AGFrame.names z.2 (σ z.1).val) := by
  unfold eraw
  simp only [Prod.forall]
  rfl

lemma simplex_iff :
    Can (ERING R, ESCH R X, EBASE R s, ALL (q : ℕ) (σ : C(simplex q, X.pt s)),
      (getE σ ⟶ₑ simplexFormula σ) ∧ₑ (simplexFormula σ ⟶ₑ getE σ)) := by
  eff_intro' R X s q σ
  rw [simplexFormula_eq]
  eff_split
  · eff_intro σalg
    eff_apply ESABase.raw
    esa_eff
  · eff_intro σalg
    eff_change esa σ
    eff_apply AnSA.fiber_ofName
    · eff
    · eff
    · eff
    · eff_apply ESABase.of_raw
      eff_apply σalg

lemma atom_iff :
    Can (ERING R, ECELL R A, EBASE R s, ALL (n : ℤ) (g : (frame A s).gen n),
      (getE g ⟶ₑ atom g) ∧ₑ (atom g ⟶ₑ getE g)) := by
  eff_intro' R A s n g
  let σ : C(simplex g.q, (A.X g.i).pt s) := g.s
  eff_split
  · eff_intro hg
    eff_change getE g.i ∧ₑ getE g.q ∧ₑ getE σ at hg
    eff_split
    · eff
    eff_split
    · eff
    eff_apply simplex_iff R (A.X g.i) s g.q σ eff_fst <;> eff
  · eff_intro hg
    eff_change getE g.i ∧ₑ getE g.q ∧ₑ simplexFormula σ at hg
    eff_change getE g.i ∧ₑ getE g.q ∧ₑ getE σ
    eff_split
    · eff
    eff_split
    · eff
    eff_apply simplex_iff R (A.X g.i) s g.q σ eff_snd <;> eff

lemma chain_iff :
    Can (ERING R, ECELL R A, EBASE R s, ALL (n : ℤ) (c : (frame A s).gen n →₀ ℚ),
      (getE c ⟶ₑ chain c) ∧ₑ (chain c ⟶ₑ getE c)) := by
  eff_intro' R A s n c
  eff_split
  · eff_intro hc
    eff_obtain l hl := hc
    eff_use l
    eff_split
    · eff_split
      · eff
      eff_intro i
      eff_split
      · eff_apply atom_iff R A s n (l.get i).1 eff_fst <;> eff
      · eff
    · exact hl
  · eff_intro hc
    eff_obtain l hl := hc
    eff_use l
    · eff_split
      · eff
      eff_intro i
      eff_split
      · eff_apply atom_iff R A s n (l.get i).1 eff_snd <;> eff
      · eff_change getE (l.get i).2
        eff
    · exact hl

open FramePerf

lemma decode :
    Can (ERING R, ECELL R A, EBASE R s, INPUT n,
      ALL f : A.HB s ℚ n →ₗ[ℚ] ℚ, coordinate f ⟶ₑ getE f) := by
  eff_intro' R A s n f +hf
  eff_obtain c hc := hf
  eff_have : getE c
  · eff_apply chain_iff R A s n c eff_snd <;> eff
  rw [← hc.2, functional]
  have := hc.1
  eff

variable [SATopology] [FullMapAPI] [FreeAbAPI]

lemma encode :
    Can (ERING R, ECELL R A, EBASE R s, INPUT n,
      INPUT f : A.HB s ℚ n →ₗ[ℚ] ℚ, coordinate f) := by
  eff_intro' R A s n f
  eff_obtain c hc := dual_cycle (frame A s) ℚ n f
  · eff_apply present_singular _ (AlgebraicGeometry.SFT.anFunctor s) A
    eff
  · eff
  · eff
  · eff
  · eff
  eff_use c
  eff_split
  · eff_apply chain_iff R A s n c eff_fst <;> eff
  · exact hc

end BasisFormat

public theorem BettiBasisAPI.assemblyStep [AnSA] [SATopology]
    [FullMapAPI] [FreeAbAPI] [BettiCompute] : BettiBasisAPI where
  read := by
    eff_intro' R A s n ι b +codes
    eff_have : getE (fun i => b.coord i)
    · eff_intro i
      eff_apply BasisFormat.decode
      · eff
      · eff
      · eff
      · eff
      · eff_apply codes
        eff
    rw [← b.ofEquivFun_equivFun]
    eff_apply Vector.basis_ofEquivFun
    · eff
    · eff
    · eff
    eff_apply Vector.linearEquiv_of_coe
    · eff
    · eff
    · eff_intro x i
      eff_change getE (b.coord i x)
      eff
  write := by
    eff_intro' R A s n ι b i
    eff_apply BasisFormat.encode <;> eff

end OAI.NumberTheory.Transcendence.Effective
