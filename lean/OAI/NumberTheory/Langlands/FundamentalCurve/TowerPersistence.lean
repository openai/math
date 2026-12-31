module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PersistenceCuts
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.DescentAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI
import OAI.NumberTheory.Langlands.Base.Preserves.ArtinExtend
import OAI.NumberTheory.Langlands.Base.Preserves.TapeMatches
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Descends
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalCoordinates
import OAI.NumberTheory.Langlands.QuotientSeparation

/-!
# Tower persistence

Descend a new level along the strong extension, matching enough
evaluation coordinates to compare it to each level of a cofinal sequence.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Filter Tower

variable {B C : Base} {T : Tower B} [T.Valid] {m : Map B.R C.R}

private theorem descends (h : TapeMap.Descends m B.P C.P) (q : ℕ → LieQuotient T.K) :
    T.Descends m q := by
  choose x hx _ he using fun i (p : (T.motion (q i)).retained) =>
    Place.exists_countable_eval _ ((Valid.level (q i)).continuous_h p p.property)
  intro G _ _ _ _ _ d hd
  obtain ⟨_, _, ht, hl⟩ := hd.exists_witness
  obtain ⟨_, _, b, ht', hl', _, hb⟩ := h ht hl (⋃ i, ⋃ p, x i p)
    (Set.countable_iUnion fun i => Set.countable_iUnion (hx i))
  refine ⟨b, hl'.isLevel ht', fun i => ?_⟩
  filter_upwards [hd.retained_mem, (Valid.level (q i)).retained_mem] with p hp hp' e
  obtain ⟨e',h1,h2⟩ := hb p hp e
  exact ⟨e', Prod.ext rfl h1, Prod.ext rfl (he i ⟨p,hp'⟩ _ _ fun X hX =>
    h2 X (Set.mem_iUnion₂.mpr ⟨_,_,hX⟩))⟩

public theorem towerPersistence_of_apis [TapeMap.DescentAPI] [LevelPersistenceAPI]
    [HaveCanSpec] [HaveTiltTrick] [EvalMPAPI] : TowerPersistenceAPI where
  valid := by
    intro B C _ _ T _ _ m hs hp
    obtain ⟨q,_,hq⟩ := LieQuotient.exists_cofinal T.K
    obtain ⟨_,he⟩ := B.exists_ec
    exact valid_of_descends hp.artin_extend
      (fun r => (LevelPersistenceAPI.extend hs hp _ (Valid.level (T := T) r)).1) hq
      (descends (TapeMap.DescentAPI.descends he inferInstance (hp.tape_matches hs)) q)

end OAI.NumberTheory.Langlands.FundamentalCurve
