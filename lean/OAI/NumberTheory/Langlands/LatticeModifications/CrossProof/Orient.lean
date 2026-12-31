module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Wing
public import OAI.NumberTheory.Langlands.LatticeModifications.PanelCanonical
public import OAI.NumberTheory.Langlands.AG.Chern
import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import OAI.NumberTheory.Langlands.AG.ChowHomotopy
import OAI.NumberTheory.Langlands.AG.Op.RightFactor

/-! # Projective law for a wing stage -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
open AG Space chain

open Corr.Recipe Op

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  [ChowBM k] [Biv (Space k)] [Orientation k]
  [ChowModelAPI k] [Grass.API] [ProjChowAPI k] [FlatAPI k] [ChernAPI k]

section Transport

open Limits

variable {C : Type 1} [Category.{1} C] [HasPullbacks C] [BM C] [Biv C]
  {X Y Z : C} {f : Y ⟶ X} {g : Z ⟶ Y} {m : Z ⟶ X}

omit [Grass.API] in
lemma proj_back {ξ : A Y} {r : ℕ} (hg : BEquiv g) {a : Op m} (e : g ≫ f = m)
    (h : (a.post g e).ProjLaw ξ r) :
    a.ProjLaw (A.pull g ξ) r := by
  subst m
  refine ⟨hg.proper.comp h.proper, ?_⟩
  intro T V _ _ u w r' s
  obtain ⟨U, v, t, s₀⟩ := obtain_pb f u
  let q := s₀.lift (w ≫ g) r' ((Category.assoc ..).trans s.w)
  have e : q ≫ t = r' := s₀.lift_snd ..
  have sq : IsPullback w q g v :=
    .of_bot (e.symm ▸ s) (s₀.lift_fst ..).symm s₀
  have := h.proper.rep s₀
  have pq := hg.proper.base sq
  have put i x :
      projPut (a.post g rfl) ξ s₀ i x =
        push q (projPut a (A.pull g ξ) s i x) := by
    simp only [projPut, LinearMap.comp_apply, ← map_pow, A.cap_pull]
    rw [post_act _ hg.proper h.proper.rep s₀ sq e s, A.cap_push pq, sq.w]
  have get i x : projGet ξ s₀ i (push q x) = projGet (A.pull g ξ) s i x := by
    simp only [projGet, LinearMap.comp_apply, ← map_pow, A.cap_pull]
    rw [A.cap_push pq, ← push_comp pq (h.proper.base s₀), e, sq.w]
  refine ⟨⟨fun {i j} hij x => ?_⟩, fun x => ?_⟩
  · rw [← get, ← put]; exact (h.basis s₀).pair hij x
  · obtain ⟨b, hb⟩ := (h.basis s₀).spanning (push q x)
    refine ⟨b, (hg.bijective sq).injective ?_⟩
    simp only [map_sum, ← put, hb]

end Transport

section

variable {X Y : Space k} {f : X ⟶ Y} {r : ℕ} {L : QC X}

omit [ChowModelAPI k] [Grass.API] [ProjChowAPI k] [FlatAPI k] in
lemma pull_chern {M : QC Y} {n : ℕ} (h : M.HasRank n)
    (e : Nonempty (L ≅ (QC.pull f).obj M)) :
    A.pull f (chern M 1) = chern L 1 :=
  (chern_pull h.isBundle f 1).symm.trans (chern_iso (h.pull f).isBundle e.some.symm _)

variable (p) in
structure Stage (f : X ⟶ Y) (r : ℕ) (L : QC X) where
  a : Op f
  pb : OrdinaryPB p r f a L
  degree : a.HasDegree (1-r)
  strong : 0 < r → a.Strong (1-r)
  law : a.ProjLaw (chern L 1) r

lemma Presents.stage [Zariski X] [Zariski Y] [PerfectLocal p X] [IsPerfect p X]
    (h : Presents p r f L) : Nonempty (Stage p f r L) := by
  obtain ⟨V, hV, g, e, pe, id⟩ := h
  have : Zariski (Grass V 1) := (Grass.representable_π ..).relZariski.dom
  let a := (flatOp _).thenAs pe.bequiv.op e
  have pg := (projLaw hV).proper
  have post : a.post g e = flatOp _ := thenEquiv_post pg.rep _ _ e
  have pl : a.ProjLaw (chern L 1) r := by
    rw [← pull_chern (Grass.hasRank_Q ..) id]
    apply proj_back pe.bequiv e
    rw [post]
    exact projLaw hV
  have hs (hr : 0 < r) : a.Strong (1-r) := by
    have sh := (grass_smooth hV 1).strong.thenAs pe.homotopy.toStrong e
    rwa [one_mul, show -(↑(r-1 : ℕ) : ℤ) + 0 = 1-r by omega] at sh
  refine ⟨a, ⟨inferInstance, inferInstance, inferInstance, pl.proper,
    V, hV, g, e, pe, pe.bequiv.proper, post, id⟩, ?_, hs, pl⟩
  by_cases hr : 0 < r
  · exact (hs hr).degree
  · have zero : a = 0 :=
      (pl.ops (.id _) (Category.comp_id _)).detect fun i hi => by omega
    rw [zero]; exact (graded _ _).zero_mem

end

variable (p k) {n : ℕ} {E : Type} [Finite E] [ChainOrientation p k n E]
  [PanelNormalization p k n E] (s : Step n E)

lemma step_law (hs : s.rank = 1) :
    (ChainOrientation.step s (p := p) (k := k)).ProjLaw (chern (singleLine p k s) 1) n := by
  obtain ⟨V, hV, e, eq, id⟩ := panel_pb p k s hs
  rw [singleLine, ← pull_chern (Grass.hasRank_Q ..) id, A.pull_comp]
  refine proj_back (panel_bequiv ..) (panel_π ..) ?_
  rw [PanelNormalization.panel]
  have pl := (projLaw hV).base (.of_horiz_isIso (g := 𝟙 _)
    ⟨eq.trans (Category.comp_id _).symm⟩)
  rw [flatOp_base (grass_smooth hV 1).flat] at pl
  exact pl

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
