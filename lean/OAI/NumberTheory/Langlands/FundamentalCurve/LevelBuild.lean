module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diagram
public import OAI.NumberTheory.Langlands.LevelAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProjBasic

/-!
# Building a tower from a separating cone

Here, everything except Artin projection. The cone determines how to
project to each level. Conversely the skew quotient theorem ensures
**all** time-preserving Lie quotients exist as levels. Any choice of these
for the straight Lie quotients gives a tower compatible with the cone.
All transition and cofinality properties follow.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Function TimeGroup

class LevelDirectedAPI : Prop where
  directed (B : Base) [B.Valid] : IsDirectedOrder (LevelObject B.P)

variable {B : Base}
variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]

namespace MotionCone

open LevelObject

/-- Correspondence of tower and cone. -/
structure Matches (T : Tower B) (C : MotionCone B.P T.K) : Prop where
  level (q : LieQuotient T.K) : (T.motion q).IsLevel
  cofinite (q : LieQuotient T.K) : (T.motion q).retained ∈ Filter.cofinite
  proj (q : LieQuotient T.K) : C.proj (.of _ (level q)) = map q.proj

namespace Matches

variable [IsDirectedOrder (LevelObject B.P)] {T : Tower B}
    {C : MotionCone B.P T.K} (h : Matches T C)

include h

theorem transition {q r : LieQuotient T.K} (e : q ≤ r) :
    (T.motion r).Transition (T.motion q) (map (LieQuotient.projOfLE e)) := by
  refine (C.transition_iff (i := .of _ (h.level q)) (j := .of _ (h.level r))).mpr ?_
  rw [h.proj, h.proj]
  exact DFunLike.ext _ _ fun z => Prod.ext rfl (LieQuotient.projOfLE_proj e _)

theorem tower_proj (i : LevelObject B.P) :
    T.Proj i.m (C.proj i) := by
  let q := LieQuotient.ofHom (compactPart (C.proj i))
  let j := LevelObject.of _ (h.level q)
  obtain ⟨f, -, he⟩ := ((C.time j).factor_iff (C.surjective j) (C.time i)).mpr (by
    unfold j
    rw [h.proj, compactKer_map, q.ker_proj]
    exact le_rfl)
  exact ⟨q, f, C.transition_iff.mpr he, by rw [← h.proj q]; exact he⟩

theorem valid (hg : T.GalCompatible) : T.Valid where
  level := h.level
  retained_cofinite := h.cofinite
  transition := h.transition
  exists_proj m hm := ⟨_, h.tower_proj (.of m hm)⟩
  gal := hg

end Matches

variable [B.Valid] [SkewQuotientAPI] [IsDirectedOrder (LevelObject B.P)]
    [Nonempty (LevelObject B.P)]
    {K : Type} [Group K] [TopologicalSpace K]
    (C : MotionCone B.P K)

theorem realize [CompactSpace K]
    (f : TimeGroup K →ₜ* TimeGroup G) (hf : TimePreserving f) (hs : Surjective f) :
    ∃ (m : PrimeMotion B.P G) (hm : m.IsLevel),
      C.proj (.of m hm) = f ∧ m.retained ∈ Filter.cofinite := by
  obtain ⟨i, g, hg, rfl⟩ := C.factor f hf
  have hs' : Surjective g := by
    intro y
    obtain ⟨z, rfl⟩ := hs y
    exact ⟨C.proj i z, rfl⟩
  obtain ⟨m, hm, ht, hco⟩ := i.level.quotient hg hs'
  refine ⟨m, hm, ?_, hco⟩
  exact (C.transition ht).symm

theorem exists_matches [GalCompact K] :
    ∃ m : ∀ q : LieQuotient K, PrimeMotion B.P q.G, Matches ⟨K, m⟩ C := by
  choose m hm hp hc using fun q : LieQuotient K =>
    C.realize (map q.proj) (.map _) ((TimePreserving.map _).surjective q.proj_surjective)
  exact ⟨m, hm, hc, hp⟩

end MotionCone

/-- Compact Hausdorff groups have separating Lie quotients. -/
class LieQuotientSeparationAPI : Prop where
  ext {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
      [T2Space K] {x y : K} :
    (∀ q : LieQuotient K, q.proj x = q.proj y) → x = y

namespace Tower

variable (T : Tower B) [T.Valid]

include T in
theorem nonempty_level : Nonempty (LevelObject B.P) :=
  ⟨.of _ (T.isLevel ⊥)⟩

include T in
theorem directed_level : IsDirectedOrder (LevelObject B.P) := by
  constructor
  intro i j
  obtain ⟨q, f, g, hf, hg⟩ := T.directed i.level j.level
  exact ⟨.of _ (T.isLevel q), ⟨_, hf⟩, ⟨_, hg⟩⟩

variable [LieQuotientSeparationAPI]

/-- The full skew cone. -/
def cone : MotionCone B.P T.K where
  proj i := T.proj i.m
  time i := (T.proj_proj i.level).timePreserving
  surjective i := (T.proj_proj i.level).surjective i.level
  compat {i j} h := ((T.proj_proj j.level).trans (LevelObject.transition_arrow h)).unique
    (T.proj_proj i.level)
  ext {x y} e := by
    have h (q : LieQuotient T.K) : map q.proj x = map q.proj y := by
      rw [← T.proj_motion_eq q]
      exact e (.of _ (T.isLevel q))
    have hf := congrArg Prod.fst (h ⊥)
    exact Prod.ext hf
      (LieQuotientSeparationAPI.ext fun q => congrArg Prod.snd (h q))

theorem matches_cone : MotionCone.Matches T T.cone :=
  ⟨T.isLevel, T.retained_cofinite, T.proj_motion_eq⟩

/-- Inverse limit characterization. -/
theorem limit :
    Topology.IsClosedEmbedding
      (fun z : T.Z => fun i : LevelObject B.P => T.proj i.m z) ∧
    ∀ x : ∀ i : LevelObject B.P, i.Z,
      (∀ ⦃i j⦄ (h : i ≤ j), LevelObject.arrow h (x j) = x i) →
      ∃! z : T.Z, ∀ i : LevelObject B.P, T.proj i.m z = x i := by
  have := T.nonempty_level
  have := T.directed_level
  exact ⟨T.cone.embedding, T.cone.lift⟩

theorem realize_proj [B.Valid] [SkewQuotientAPI]
    (f : T.Z →ₜ* TimeGroup G) (hf : TimePreserving f) (hs : Surjective f) :
    ∃ m : PrimeMotion B.P G, m.IsLevel ∧ T.Proj m f ∧ m.retained ∈ Filter.cofinite := by
  have := T.nonempty_level
  have := T.directed_level
  obtain ⟨m, hm, rfl, hc⟩ := T.cone.realize f hf hs
  exact ⟨m, hm, T.proj_proj hm, hc⟩

end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve
