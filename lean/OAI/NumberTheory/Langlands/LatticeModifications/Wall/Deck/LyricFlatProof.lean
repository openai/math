module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.LyricFlat
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lyric.LyricCost
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Plumbing
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.AmpleAPI

/-! # Proof of LyricFlat -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck

open AlgebraicGeometry.Langlands

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
  {Y : Deck O σ} {D : Setting R} {r : Reading D O}
  {F : FieldOver R.toGround} {C : Scene S F} {ct : Y.Activation r C} {P : Y.Spar}

open Lyric

variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
  [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
  (a : (A →ₐ[F.K] F.K) → C.Framed) (d : D.Stone) (w : F.FlatVec σ A)

private lemma sits_gen {B : R.Alg} (x : O.space B)
    (h : IsUnit (core.proj R.p _ (O.t.app x))) (p) :
    point x p ∈ O.generic := by
  rintro ⟨⟨C,y,q⟩,e⟩
  obtain ⟨D,hD,_,a,b,-,-,he⟩ := (point_eq_iff_field ..).mp e.symm
  have z : R.line.map a (O.t.app x) = (0 : R.Coord (CommAlgCat.of R.k D)) := he.trans (map_zero (core.map R.p b).hom)
  apply (h.map a.hom).ne_zero
  exact (ConcreteCategory.congr_hom (core.map_proj _ _) _).symm.trans
    ((congrArg (core.proj R.p _) z).trans (map_zero (core.proj _ _).hom))

private lemma proj_bij (B : R.Alg) [PerfectRing B R.p] :
    Function.Bijective (core.proj R.p B) :=
  (ConcreteCategory.isIso_iff_bijective _).mp inferInstance

private lemma trader (hy : Y.Valid) (x : O.space (F.perf A).poolBall)
    (ht : core.proj R.p _ (O.t.app x) = (F.perf A).incl.poolBallMap ct.t)
    (hm : ∀ z, Y.map.app (ct.pt d (a z) (w.atPt z)) =
      O.space.map (F.eval z).poolBallMap x) :
    ∃ y : Y.space (F.perf A).pool, Y.map.app y = O.space.map (F.perf A).intoPool x ∧
      IsUnit (Y.bareParam.val y) ∧ ∀ z, Y.space.map (F.eval z).poolMap y =
      Y.space.map (spend F) (ct.pt d (a z) (w.atPt z)) := by
  choose v hv using fun i => (proj_bij (F.perf A).poolBall).2 (w i)
  let Z := prod O.space (R.meadow σ)
  let b : Z (F.perf A).poolBall := (x,v)
  let p := Z.map (F.perf A).intoPool b
  have hne : ct.t ≠ 0 := fun h => by have := ct.pos; simp [h] at this
  have unit : IsUnit (core.proj R.p _ (O.t.app (O.space.map (F.perf A).intoPool x))) := by
    rw [O.t.naturality]
    refine (ConcreteCategory.congr_hom (core.map_proj R.p (F.perf A).intoPool) _).symm ▸ ?_
    refine (congrArg IsUnit (congrArg (F.perf A).intoPool ht)).mpr ?_
    exact (show IsUnit (ct.t : F.K) from isUnit_iff_ne_zero.mpr (fun e => hne (Subtype.ext e))).map
      (F.perf A).incl.poolMap.hom
  have g : ∀ q, ptMap prod.fst (point p q) ∈ O.generic := sits_gen _ unit
  obtain ⟨y,ey,_⟩ := hy.iso p g
  have e : Y.map.app y = O.space.map (F.perf A).intoPool x := congrArg Prod.fst ey
  refine ⟨y,e,?_,fun z => ?_⟩
  · rw [← e] at unit
    exact unit
  have ez : Y.project.app (ct.pt d (a z) (w.atPt z)) =
      Z.map (F.eval z).poolBallMap b := by
    refine Prod.ext (hm z) (funext fun i => (proj_bij F.ring).1 ?_)
    refine ((ct.arrived ..).vec i).trans ?_
    exact ((ConcreteCategory.congr_hom (core.map_proj R.p (F.eval z).poolBallMap) (v i)).trans
      (congrArg (F.eval z).poolBallMap (hv i))).symm
  apply hy.iso.unique_app
  · intro q
    rw [Y.project.naturality,ey,point_map]
    exact g _
  · rw [Y.project.naturality,Y.project.naturality,ey,ez]
    dsimp only [p]
    rw [← Z.map_comp, ← Z.map_comp]
    rfl

private lemma twist [AmpleAPI] {X : Space R.k} {L : QC.Line X} (h : Ample L)
    (M : QC.Line X) : ∃ T : QC.Line X, T.sheaf.Generated ∧ (M.mul T).sheaf.Generated := by
  have fin (Z : QC.Line X) : Z.sheaf.IsFinite := fun _ x => (Z.isLine x).finite
  obtain ⟨n,g,u⟩ := ((h.eventually_generated (fin M)).and
    (h.eventually_generated (fin (QC.Line.one X)))).exists
  exact ⟨L.pow n,u.of_iso (QC.tensorLid _),g⟩

section
variable [Plumbing R] [ChartedAPI R.k] (hy : Y.Valid)
    (hσ : PerfectQP (R.meadow σ)) {B : R.Alg} (g : Spec B ⟶ O.space) (b : PerfectQP (Spec B))
    (x : B ⟶ (F.perf A).poolBall)
    (ht : core.proj R.p _ (O.t.app (g.app x)) = (F.perf A).incl.poolBallMap ct.t)
    (h : ∀ z, r.Arrived ct.t (a z).pilot d (g.app (x ≫ (F.eval z).poolBallMap)))

include hy hσ b ht h

private lemma bazaar :
    ∃ (X : Space R.k) (f : X ⟶ Y.space) (p : Bazaar F A X),
      PerfectQP X ∧ IsUnit (Y.bareParam.val (f.app p.trader)) ∧
      (∀ z, f.app (p.client z) = ct.pt d (a z) (w.atPt z)) ∧
      ((∀ z z', x ≫ (F.eval z).poolBallMap ≫ F.red = x ≫ (F.eval z').poolBallMap ≫ F.red) →
      (∀ z z', Y.space.map F.red (ct.pt d (a z) (w.atPt z)) =
        Y.space.map F.red (ct.pt d (a z') (w.atPt z'))) → Calm p) := by
  let client e := ct.pt d (a e) (w.atPt e)
  have hc (e) : Y.map.app (client e) = g.app (x ≫ (F.eval e).poolBallMap) :=
    (Plumbing.unique hy.layer r ct.pos _ _).unique (ct.arrived ..).layer (h e)
  obtain ⟨y,hy₁,hy₂,hy₃⟩ := trader a d w hy (g.app x) ht
    (fun e => (hc e).trans (g.naturality ..))
  let X := pb Y.project (prod.map g (𝟙 (R.meadow σ)))
  have nat {K K' L} (i : K ⟶ L) (i' : K' ⟶ L) (q q')
      (e : Y.space.map i q = Y.space.map i' q') :
      (R.meadow σ).map i (Y.vec.app q) = (R.meadow σ).map i' (Y.vec.app q') := by
    rw [← Y.vec.naturality, ← Y.vec.naturality, e]
  let p : Bazaar F A X := {
    trader := ⟨(y, x ≫ (F.perf A).intoPool, Y.vec.app y),
      Prod.ext (hy₁.trans (g.naturality ..).symm) rfl⟩
    client e := ⟨(client e, x ≫ (F.eval e).poolBallMap, Y.vec.app (client e)),
      Prod.ext (hc e) rfl⟩
    same e := Subtype.ext (Prod.ext (hy₃ e) (Prod.ext rfl (nat _ _ _ _ (hy₃ e)))) }
  refine ⟨_,pb.fst ..,p, hy.proper.rep (pb.isPullback ..) (b.prod hσ), hy₂, fun _ => rfl, ?_⟩
  intro hx ha e e'
  exact Subtype.ext (Prod.ext (ha e e') (Prod.ext (hx e e')
    (nat _ _ _ _ (ha e e'))))

open Berk in
theorem lyric_bazaar [AmpleAPI] (m) :
    let v z := ct.recite m d (a z) (w.atPt z)
    (∃ u : Berk A → ℝ, Continuous u ∧ ∀ z, u (Berk.pt z) = v z) ∧
    ((∀ z z', x ≫ (F.eval z).poolBallMap ≫ F.red = x ≫ (F.eval z').poolBallMap ≫ F.red) →
      (∀ z z', Y.space.map F.red (ct.pt d (a z) (w.atPt z)) =
        Y.space.map F.red (ct.pt d (a z') (w.atPt z'))) → HarmOn Set.univ v) := by
    obtain ⟨X,f,p,q,u,e,c⟩ := bazaar a d w hy hσ g b x ht h
    obtain ⟨L,h⟩ := q.exists_ample
    have := h.compact
    have val := Lyric.divReal p f u (fun z => by rw [e]; exact ct.bare_ne _ _ _) (twist h) m
    have eq (z) (hne) :
        VDivR.eval (F.valEnv zero_lt_one) (f.app (p.client z)) hne m =
          ct.recite m d (a z) (w.atPt z) := by
      rw [ct.recite_apply]
      congr 2
      exact e z
    have val' : Lyric.Valid p (fun z => ct.recite m d (a z) (w.atPt z)) :=
      (congrArg (Lyric.Valid p) (funext fun z => eq z _)).mp val
    exact ⟨val'.1,fun hn hh => val'.2 (c hn hh)⟩

end

theorem lyricFlatProof (R : Roster) [AmpleAPI] [Plumbing R] [ChartedAPI R.k]
    (hm : ∀ (ι : Type) [Finite ι], PerfectQP (R.meadow ι)) : LyricFlat R where
  smooth := by
    intro S O σ _ Y D r F C hy ct m A _ _ _ _ _ _ d a w
    obtain ⟨B,g,b,x,z,ht,h⟩ := Plumbing.flat hy.layer r ct.pos a d
    have t := lyric_bazaar (ct := ct) a.eval d w hy (hm _) g b.domain x ht (fun e => (h e).1) m
    exact ⟨t.1,t.2 (fun e e' => (h e).2.trans (h e').2.symm)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck
