module

public import OAI.NumberTheory.Langlands.ScoreTensorSpace
public import OAI.NumberTheory.Langlands.ScoreRep
import OAI.NumberTheory.Langlands.RankLimit.ScoreRepOps
import OAI.NumberTheory.Langlands.RankLimit.HasScore.ScoreLimitOps

/-!
# Passing tensor score constructions to limits
-/

public section

open Filter hiding map_top
open Topology

namespace OAI.NumberTheory.Langlands.RankLimit

variable {I : Type*} {U : UFrame I} {a b c : I → ℝ}
  {L : I → Type*} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  {L' : Type*} [CompleteLattice L'] [Ranked L'] [CutOK L']
  {M : I → Type*} [∀ i, CompleteLattice (M i)] [∀ i, Ranked (M i)] [∀ i, CutOK (M i)]
  {M' : Type*} [CompleteLattice M'] [Ranked M'] [CutOK M']
  {N : I → Type*} [∀ i, CompleteLattice (N i)] [∀ i, Ranked (N i)] [∀ i, CutOK (N i)]
  {N' : Type*} [CompleteLattice N'] [Ranked N'] [CutOK N']
  {R : RankLimit U L a L'} {S : RankLimit U M b M'}

lemma HasScore.via_hom {f : ∀ i, Score (L i)} {F : Score L'} (hf : R.HasScore f F)
    (T : RankLimit U N c N') (p : ∀ i, RankHom (L i) (N i)) (q : RankHom L' N')
    (h : ∀ x, T (fun i => p i (x i)) = q (R x)) :
    T.HasScore (fun i => (p i).mapScore (f i)) (q.mapScore F) where
  lower t := by
    rw [RankHom.gt_mapScore]
    exact (q.monotone (hf.lower t)).trans (h _).ge
  upper t := by
    rw [RankHom.ge_mapScore]
    exact (h (fun i => (f i).ge t)).le.trans (q.monotone (hf.upper t))

lemma Rep.via_hom {f : ∀ i, Score2 (L i)} {F : Score2 L'} (hf : R.Rep f F)
    (T : RankLimit U N c N') (p : ∀ i, RankHom (L i) (N i)) (q : RankHom L' N')
    (h : ∀ x, T (fun i => p i (x i)) = q (R x))
    {s : I → ℝ} (hs : Tendsto s U.f (𝓝 q.scale))
    (he : ∀ᶠ i in U.f, c i * (p i).scale = s i * a i) :
    T.Rep (fun i => (p i).mapScore2 (f i)) (q.mapScore2 F) := by
  refine ⟨hf.hasScore.via_hom T p q h, ?_⟩
  change Tendsto (fun i => c i * ((p i).mapScore (f i)).pair ((p i).mapScore (f i)))
    U.f (𝓝 ((q.mapScore F).pair (q.mapScore F)))
  rw [RankHom.pair_mapScore]
  refine (hs.mul hf.moment).congr' ?_
  filter_upwards [he] with i hi
  rw [RankHom.pair_mapScore, ← mul_assoc, ← hi, mul_assoc]

variable (T : RankLimit U N c N') (p : ∀ i, IndepPair (L i) (M i) (N i))
  (q : IndepPair L' M' N')
  (h : ∀ x y, T (fun i => (p i).rect (x i) (y i)) = q.rect (R x) (S y))

include h

omit [∀ i, CutOK (L i)] [CutOK L'] [∀ i, CutOK (N i)] [CutOK N'] in
private lemma left (x) : T (fun i => (p i).leftHom (x i)) = q.leftHom (R x) := by
  have e := h x ⊤
  rw [map_top, IndepPair.rect_top] at e
  change T (fun i => (p i).rect (x i) ⊤) = _ at e
  simp only [IndepPair.rect_top] at e
  exact e

omit [∀ i, CutOK (M i)] [CutOK M'] [∀ i, CutOK (N i)] [CutOK N'] in
private lemma right (y) : T (fun i => (p i).rightHom (y i)) = q.rightHom (S y) := by
  have e := h ⊤ y
  rw [map_top, IndepPair.top_rect] at e
  change T (fun i => (p i).rect ⊤ (y i)) = _ at e
  simp only [IndepPair.top_rect] at e
  exact e

lemma HasScore.tensor {f : ∀ i, Score (L i)} {F : Score L'}
    {g : ∀ i, Score (M i)} {G : Score M'}
    (hf : R.HasScore f F) (hg : S.HasScore g G) :
    T.HasScore (fun i => (p i).tensor (f i) (g i)) (q.tensor F G) :=
  (hf.via_hom T _ _ (left T p q h)).add (hg.via_hom T _ _ (right T p q h))

lemma Rep.tensor {f : ∀ i, Score2 (L i)} {F : Score2 L'}
    {g : ∀ i, Score2 (M i)} {G : Score2 M'}
    (he : ∀ᶠ i in U.f, c i = a i * b i)
    (hf : R.Rep f F) (hg : S.Rep g G) :
    T.Rep (fun i => (p i).tensor2 (f i) (g i)) (q.tensor2 F G) := by
  have hr := R.tendsto_rk ⊤
  have hs := S.tendsto_rk ⊤
  rw [map_top] at hr hs
  change T.Rep
    (fun i => (p i).leftHom.mapScore2 (f i) + (p i).rightHom.mapScore2 (g i))
    (q.leftHom.mapScore2 F + q.rightHom.mapScore2 G)
  refine (hf.via_hom T (fun i => (p i).leftHom) q.leftHom (left T p q h) hs ?_).add
    (hg.via_hom T (fun i => (p i).rightHom) q.rightHom (right T p q h) hr ?_)
  · filter_upwards [he] with i hi
    rw [hi]
    change a i * b i * rk (⊤ : M i) = b i * rk (⊤ : M i) * a i
    ring
  · filter_upwards [he] with i hi
    rw [hi]
    change a i * b i * rk (⊤ : L i) = a i * rk (⊤ : L i) * b i
    ring

end OAI.NumberTheory.Langlands.RankLimit
