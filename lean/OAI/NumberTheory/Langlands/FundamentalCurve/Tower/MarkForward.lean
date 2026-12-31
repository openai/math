module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lens
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.PhaseAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.PersistenceCuts
public import OAI.NumberTheory.Langlands.ArtinLaw
public import OAI.NumberTheory.Langlands.BaseAmbient

/-!
# Level tapes transported to extensions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

open TapeMap

variable [B.Valid] [PhaseAPI] [HaveTiltTrick] [HaveCanSpec] [PersistenceAPI]
    {B' : Base} [B'.Valid] [B'.R.NeutralTensor] {m : Map B.R B'.R}
    (hs : m.Strong) (hp : B.Preserves B' m) {r : ℝ} {t : Tape B.P r}

include hs hp

omit [B.R.NeutralTensor] [PhaseAPI] [PersistenceAPI] [B'.R.NeutralTensor] in
theorem matches_set (s) : m.Matches B.P B'.P s :=
  ⟨hs, B.valid_P.mono (Set.subset_univ _), B'.valid_P.mono (Set.subset_univ _),
    fun _ => hp.place _ _⟩

private theorem compatible (q : LieQuotient T.K) (l : t.Label q.G)
    (h : Level.Compatible (T := T) q l) :
    Level.Compatible (T := T.map B' m) q (l.map m B'.P) := by
  obtain ⟨d,hd,hproj,hphase⟩ := h
  exact ⟨_, (LevelPersistenceAPI.extend hs hp _ hd).1, hproj.extend B' m,
    PhaseAPI.phase_map (matches_set hs hp _) hphase⟩

variable [SecondCountableTopology T.K]

theorem Level.IsTape.forwardLabel {M : T.Level} {l : t.Label M.K} (hl : M.IsTape l) :
    (M.map B' m).IsTape (M.forwardLabel B' m l) where
  tape := TapeAPI.valid_map (matches_set hs hp _) hl.tape
  full := TapeAPI.full_map (matches_set hs hp _) hl.full
  label := by
    have := (LabelAPI.map (matches_set hs hp _) hl.tape hl.label).valid
    cases M <;> exact this
  compatible := by
    cases M with
    | lie q => exact Tower.compatible hs hp _ _ hl.compatible
    | full => exact fun q => Tower.compatible hs hp q _ (hl.compatible q)

theorem Level.IsTape.forward_good [T.Valid] [LevelSourceAPI] {M : T.Level} {l : t.Label M.K}
    (hl : M.IsTape l) :
    (l.map m B'.P).source.Good (M.forward B' m) 1 := by
  have := T.map_valid hs hp
  have := (hl.forwardLabel hs hp).source_good
  cases M <;> exact this

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
