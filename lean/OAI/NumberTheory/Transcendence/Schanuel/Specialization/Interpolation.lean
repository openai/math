module

public import OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Calibration
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Disc
import OAI.NumberTheory.Transcendence.Schanuel.Growth.SquaredDistance
import OAI.NumberTheory.Transcendence.Schanuel.CAT.PointedLimit

/-!
# Specialization at the center of a disc

For an interpolating family stable under rapidly decaying parameter changes, a relation on the
sampling sets passes to the center. A diagonal argument converts stability along sequences
into the uniform radius bound needed for specialization.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open Filter Growth DiskDiagram

variable {ι : Type}

abbrev phase (L : Lens ι) (q : ι → L.Phase) : ι → ClosedUnitDisc :=
  fun i => ⟨L.sample i (q i), L.mem i (q i)⟩

def RapidDecay (U : Ultrafilter ι) (L : Lens ι) (z : ι → ClosedUnitDisc) : Prop :=
  ∀ C, ∀ᶠ i in U, ‖(z i : ℂ)‖ ≤ L.tiny i C

private lemma by_diagonal {U : Ultrafilter ι} {L : Lens ι}
    [CAT.UL.Free U] (p : ι → ClosedUnitDisc → Prop)
    (h : ∀ z, RapidDecay U L z → ∀ᶠ i in U, p i (z i)) :
    ∃ C, ∀ᶠ i in U, ∀ z : ClosedUnitDisc, ‖(z : ℂ)‖ ≤ L.tiny i C → p i z := by
  by_contra hn
  have bad (n : ℕ) : ∀ᶠ i in U, ∃ z : ClosedUnitDisc, ‖(z : ℂ)‖ ≤ L.tiny i n ∧ ¬p i z := by
    filter_upwards [Ultrafilter.eventually_not.mpr (not_exists.mp hn n)] with i hi
    obtain ⟨z, hz⟩ := not_forall.mp hi
    exact ⟨z, Classical.not_imp.mp hz⟩
  obtain ⟨n, hn', hbad⟩ := CAT.UL.diagonal bad
  obtain ⟨z, hz⟩ := hbad.choice
  have hz' : RapidDecay U L z := fun C => by
    filter_upwards [hz, (tendsto_natCast_atTop_atTop.comp hn').eventually
      (eventually_ge_atTop C)] with i hi hi'
    exact hi.1.trans (L.anti i hi')
  obtain ⟨_, ha, hb⟩ := (hz.and (h z hz')).exists
  exact ha.2 hb

variable [StateSpace.Facts] {J : Type} {R : DiagramScale ι J} {L : Lens ι}

lemma specialize_discs
    (free : ∃ n : ι → ℕ, Tendsto n R.U atTop)
    (s : SampleRelation R L) (X : Wire R)
    (d : ∀ j, (ι → ClosedUnitDisc) → LimitState (R.batch j) X.lab)
    (hdisc : ∀ j, Disc (d j))
    (steady : ∀ j z, RapidDecay R.U L z → d j z = d j 0)
    (h : s.boundary.Related X (fun p => d p.1 (phase L p.2))) :
    s.center.Related X (fun j => d j 0) := by
  let : CAT.UL.Free R.U := ⟨free⟩
  choose f hol cap showD using hdisc
  refine s.specialize h f ⟨hol, ⟨_, _, cap⟩, ?_⟩
    (fun j q => showD j (phase L q)) _ (fun j => showD j 0)
  intro j ε hε
  obtain ⟨C, hC⟩ := by_diagonal (U := R.U) (L := L)
    (fun i z => R.weight i * dist (f j i z) (f j i 0) ^ 2 ≤ ε)
    (fun z hz => by
      have he := (showD j z).sq_eq (showD j 0)
      rw [steady j z hz, LimitState.sq_self] at he
      exact (R.eval_eq_zero_iff.mp he).eventually (ge_mem_nhds hε))
  exact ⟨C, hC.mono fun i hi z hz => hi ⟨z, hz⟩⟩

end OAI.NumberTheory.Transcendence.Schanuel.Specialization
