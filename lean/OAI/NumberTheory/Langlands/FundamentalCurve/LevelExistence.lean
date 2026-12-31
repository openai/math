module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelBuild
import OAI.NumberTheory.Langlands.FundamentalCurve.Cone
import OAI.NumberTheory.Langlands.FundamentalCurve.GalProjection
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.GalCompatible

/-!
# Existence of a tower from directedness, quotients and central section

The small cone construction and structural implications are in
`Cone`, `Build`; here we finish by outfitting K with its Galois projection.
The given Artin projections are already straight since pure-time has
no nontrivial continuous homomorphism to a finite group.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections TimeGroup Function

namespace MotionCone

variable [ArtinLevelAPI] (B : Base) [B.Valid]

private abbrev artin (F : GField) : LevelObject B.P :=
  .of (B.artin F) (ArtinLevelAPI.level B F)

variable {B}
    {K : Type} [Group K] [TopologicalSpace K] (C : MotionCone B.P K)

private abbrev artinMap (F : GField) : K →ₜ* F.G :=
  compactPart (C.proj (artin B F))

private theorem compatible {F E : GField} (h : F ≤ E) (x : K) :
    GField.res h (artinMap C E x) = artinMap C F x := by
  have e := C.transition (i := artin B F) (j := artin B E)
    (ArtinLevelAPI.transition B h)
  exact congrArg Prod.snd (DFunLike.congr_fun e (1, x))

private theorem surj (F : GField) : Surjective (artinMap C F) :=
  (C.time _).compactPart_surjective (C.surjective _)

private theorem straight (F : GField) :
    C.proj (artin B F) = map (artinMap C F) := by
  let : Finite (artin B F).G := inferInstanceAs (Finite F.G)
  exact (C.time _).eq_map (C.surjective _)

include C in
private theorem valid [SkewQuotientAPI] [IsDirectedOrder (LevelObject B.P)]
    [CompactSpace K] [T2Space K] [IsTopologicalGroup K]
    (s : CentralSection B.P) (hsec : ∀ i t, C.proj i (t, 1) = s.app i t) :
    ∃ T : Tower B, T.Valid ∧ ∀ (i : LevelObject B.P) t, T.proj i.m (t, 1) = s.app i t := by
  obtain ⟨pr, hs, hp⟩ := exists_galois_projection (artinMap C) (surj C) (compatible C)
  let : GalCompact K := { projection := pr, projection_surjective := hs }
  have : Nonempty (LevelObject B.P) := ⟨artin B ⊥⟩
  obtain ⟨m, hm⟩ := C.exists_matches
  let T : Tower B := ⟨K, m⟩
  have : T.Valid := by
    refine hm.valid ((Tower.galCompatible_iff _).mpr (fun F => ?_))
    have e : map (GalCompact.artin K F) = C.proj (artin B F) := by
      rw [straight C F]
      exact congrArg map (DFunLike.ext _ _ fun x => hp x F)
    exact e ▸ hm.tower_proj (artin B F)
  refine ⟨T, inferInstance, fun i t => ?_⟩
  rw [(T.proj_proj i.level).unique (hm.tower_proj i)]
  exact hsec i t

end MotionCone

/-- One can realize any compatible family of central sections
as the pure-time maps in a valid tower. -/
public theorem tower_for_section [ArtinLevelAPI] [LevelDirectedAPI]
    [SkewQuotientAPI] {B : Base} [B.Valid] (s : CentralSection B.P) :
    ∃ T : Tower B, T.Valid ∧ ∀ (i : LevelObject B.P) t, T.proj i.m (t, 1) = s.app i t := by
  have := LevelDirectedAPI.directed B
  have : Nonempty (LevelObject B.P) := ⟨MotionCone.artin B ⊥⟩
  obtain ⟨K, _, _, _, _, _, C, hc⟩ := s.exists_cone_app
  exact MotionCone.valid C s hc

public theorem haveTower_of_directed [ArtinLevelAPI] [LevelDirectedAPI]
    [SkewQuotientAPI] [CentralSectionAPI] : HaveTower where
  valid B _ := by
    have := LevelDirectedAPI.directed B
    have : Nonempty (LevelObject B.P) := ⟨MotionCone.artin B ⊥⟩
    obtain ⟨s⟩ := CentralSectionAPI.exists_section B.P
    obtain ⟨T,h,_⟩ := tower_for_section s
    exact ⟨T,h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
