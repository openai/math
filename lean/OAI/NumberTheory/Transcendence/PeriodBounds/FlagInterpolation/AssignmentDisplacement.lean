module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagSides
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Conjugation

/-!
# Displacements on assignments

 Following Estimates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

open FullBand
variable {Ω I : Type} [Digit] {B : Batch Ω} [B.VanishingBatch] {t : Therm}

section
variable [FullBand.Core] [StateSpace.ActLaw] [StateSpace.ComplexFacts] [Fintype I] [DecidableEq I]

lemma conj_jack {g : Matrix I I (UltraGerm B.U ℂ)} (hg : IsUnit g) (x : ComplexBand B t I) :
    (actByGerm g x).conj = actByGerm (g.map (germConj B.U)) x.conj := by
  obtain ⟨g,rfl⟩ := matrixGerm_surjective B.U g
  rw [jack_flicker hg, conj_wire (isUnit_flicker.mp hg), ← matrix_germConj, jack_flicker]
  rw [matrix_germConj]; exact hg.map (germConj B.U).mapMatrix
end

namespace Station

variable [FullBand.Scalars] {S : Station B t} {P : PairGauge} {σ : ℕ → ℝ}
variable (h : S.Ready P σ)

namespace Ready
include h
variable [StateSpace.ActBlockLaw]

section
variable [Finite I]

lemma conj_const {p} (hp : Grid.In S.N p) : (S.const I p).conj = S.const I p.swap := by
  simp only [Station.const, conj_cfamily,h.conj hp]

lemma conj_bottom : (S.bottom I).conj = S.bottom I := h.conj_const base_in

lemma conj_top : (S.top I).conj = S.top I := h.conj_const summit_in

lemma conj_pole (s) : (S.pole I s).conj = S.pole I s.opp := by
  unfold pole
  rw [h.conj_const (pole_in _)]
  cases s <;> rfl

lemma conj_rim (s) {d : I → ℤ} (hd : InScale S.N d) :
    (S.rim s d).conj = S.rim s.opp d := by
  unfold rim edge
  rw [conj_cfamily]
  refine congrArg _ (funext fun i => ?_)
  rw [h.conj (side_in s (hd i) base_mem)]
  cases s <;> rfl

end

variable [StateSpace.TensorFacts] [StateSpace.ComplexFacts]
variable [Fintype I] [DecidableEq I]

lemma reflect [StateSpace.ActLaw] (s) {F G : Tape _ I} (hf : Fits S.N F) (hg : Fits S.N G)
    (r : Reflect F G) :
    (S.face s F).conj = S.face s.opp G := by
  obtain ⟨d,A,a,c⟩ := hf.clear S.K
  rw [h.read s hf a c, conj_jack c.unit, h.conj_rim s (a.fits_iff.mp hf),
    h.read s.opp hg (a.reflect r) c.bar]

variable (X Y : S.AdaptedOrientations I)

omit h [FullBand.Scalars] [B.VanishingBatch] [StateSpace.TensorFacts] [StateSpace.ActBlockLaw] [StateSpace.ComplexFacts] in
lemma _root_.OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Station.AdaptedOrientations.fits (X : S.AdaptedOrientations I) (s) :
    Fits S.N (X.flag s) :=
  (X.range s).fits.push X.clear.unit

lemma one_side (s) : X.part s = S.face s (X.flag s) := by
  unfold AdaptedOrientations.flag
  rw [h.face_push s (X.range s).fits X.clear, h.face_std s (X.range s), jack_flicker X.clear.unit]
  rfl

omit [StateSpace.ActBlockLaw] in
lemma both : X.total = X.part .plus ⊔ X.part .minus := by
  unfold AdaptedOrientations.total tableau
  rw [h.lineup_join (X.range _) (X.range _),wire_sup (isUnit_flicker.mp X.clear.unit)]
  rfl

lemma part (s) : X.part s ∈ Set.Icc (S.bottom I) (S.pole I s) := by
  rw [h.one_side]; exact h.face_on s (X.fits s)

lemma sq : X.total.sq Y.total =
    (X.part .plus).sq (Y.part .plus) + (X.part .minus).sq (Y.part .minus) := by
  rw [h.both,h.both]
  exact h.shard.sq (h.part X _) (h.part X _) (h.part Y _) (h.part Y _)

lemma twice [StateSpace.ActLaw] (r : Reflect (X.flag .plus) (X.flag .minus))
    {g : Matrix I I (UltraGerm B.U ℂ)} (c : Clear S.K g) (hre : g.map (germConj B.U) = g) :
    X.total.sq (actByGerm g X.total) = 2 * (X.part .plus).sq (actByGerm g (X.part .plus)) := by
  have j (s) : actByGerm g (X.part s) ∈ Set.Icc (S.bottom I) (S.pole I s) := by
    rw [← h.jack_bottom c, ← h.jack_pole c s]
    exact ⟨(actByGerm g).monotone (h.part X s).1, (actByGerm g).monotone (h.part X s).2⟩
  have e : (X.part .plus).conj = X.part .minus := by
    rw [h.one_side, h.one_side]; exact h.reflect _ (X.fits _) (X.fits _) r
  rw [h.both,(actByGerm g).map_sup,
    h.shard.sq (h.part X _) (h.part X _) (j _) (j _),← e,two_mul]
  have eq := sq_conj (X.part .plus) (actByGerm g (X.part .plus))
  rw [conj_jack c.unit,hre] at eq
  rw [eq]

end Ready
end Station
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
