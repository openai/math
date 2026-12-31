module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.JointRawLaw.JointRaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LintelPlumb
public import OAI.NumberTheory.Langlands.ChartSplit
import OAI.NumberTheory.Langlands.AG.Space.External
import OAI.NumberTheory.Langlands.MeadowOpen
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AngleLaw

/-!
# Oriented combs from absolute chart formulas
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory


namespace Ground

variable (G : Ground) {ι κ : Type}

def pile : (G.meadow ι ×ₛ G.meadow κ) ≅ G.meadow (ι ⊕ κ) where
  hom :=
    { app := fun z => Sum.elim z.1 z.2
      naturality := fun _ _ => funext fun | .inl _ => rfl | .inr _ => rfl }
  inv := prod.lift (meadow.reindex Sum.inl) (meadow.reindex Sum.inr)
  inv_hom_id := hom_ext fun _ _ => funext fun | .inl _ => rfl | .inr _ => rfl

def heading {X : Space G.k} (f : X ⟶ G.meadow ι) :
    G.line ×ₛ X ⟶ G.meadow (Unit ⊕ ι) :=
  prod.map G.lineMeadow.hom f ≫ G.pile.hom

def words {σ : Type} (e : (Unit ⊕ ι) ⊕ κ ≃ σ) :
    (G.line ×ₛ G.meadow ι) ×ₛ G.meadow κ ⟶ G.meadow σ :=
  prod.map (G.heading (𝟙 _)) (𝟙 _) ≫ G.pile.hom ≫ (meadow.reindexIso e).hom

variable {X : Space G.k}


lemma heading_open {f : X ⟶ G.meadow ι} (hf : OpenImm f) : OpenImm (G.heading f) :=
  (prod.map_stable OpenImm OpenImm.comp (fun h s => h.base s) (OpenImm.of_isIso _) hf).comp
    (OpenImm.of_isIso _)

lemma words_open {σ : Type} (e : (Unit ⊕ ι) ⊕ κ ≃ σ) : OpenImm (G.words e) :=
  (prod.map_stable OpenImm OpenImm.comp (fun h s => h.base s)
    (G.heading_open (OpenImm.of_isIso _)) (OpenImm.of_isIso _)).comp
    (OpenImm.of_isIso _)

lemma words_app {σ : Type} (e : (Unit ⊕ ι) ⊕ κ ≃ σ) {A : G.Alg}
    (z : ((G.line ×ₛ G.meadow ι) ×ₛ G.meadow κ) A)
    (i : (Unit ⊕ ι) ⊕ κ) :
    (G.words e).app z (e i) = Sum.elim (Sum.elim (fun _ => z.1.1) z.1.2) z.2 i :=
  congrArg (Sum.elim _ _) (e.symm_apply_apply i)

variable [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k]
  [FlatBasic G.k] [G.Basis] [Fintype ι]

lemma meadow_chart_id :
    G.meadowOp ι = G.chartOp _ (𝟙 _) := by
  rw [chartOp, flatOp_id, Op.thenAs_unit _ (G.meadow_strong _).rep]

lemma river_heading {f : X ⟶ G.meadow ι} (hf : OpenImm f) :
    G.river (G.chartOp _ f) = G.chartOp _ (G.heading f) := by
  have e : Function.Bijective (Sum.elim Sum.inl Sum.inr : Unit ⊕ ι → _) := by
    simp
  exact (G.chart_split (f := G.lineMeadow.hom) (h := G.heading f) e (prod.isPullback ..) (OpenImm.of_isIso _) hf rfl rfl).symm


lemma words_chart [Fintype κ] {σ : Type} [Fintype σ] (e : (Unit ⊕ ι) ⊕ κ ≃ σ) :
    boxOp (prod.isPullback ..) (G.stream ι) (G.meadowOp κ) = G.chartOp _ (G.words e) := by
  have h : Function.Bijective (Sum.elim (e ∘ Sum.inl) (e ∘ Sum.inr)) := by
    convert e.bijective using 1
    funext i; cases i <;> rfl
  rw [stream,G.meadow_chart_id (ι := ι),G.meadow_chart_id (ι := κ),
    G.river_heading (OpenImm.of_isIso _)]
  exact (G.chart_split (h := G.words e) (f := G.heading (𝟙 _)) (g := 𝟙 _) h (prod.isPullback ..) (G.heading_open (OpenImm.of_isIso _))
    (OpenImm.of_isIso _)
    (hom_ext fun _ z => funext fun i => (G.words_app e z (.inl i)).symm)
    (hom_ext fun _ z => funext fun i => (G.words_app e z (.inr i)).symm)).symm

end Ground

variable {R : Roster} {S : Shape R} {l : ℕ} [NeZero l]
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [FlatBasic R.k] [R.Basis]


lemma Comb.oriented_of_chart {x : S.atlas l (baseAlg R.k)} (c : Comb x)
    (u : c.X ⟶ R.line ×ₛ S.atlas l) (hu : OpenImm u)
    (f : S.atlas l ⟶ R.meadow (S.Full l)) (hf : OpenImm f)
    (ht : c.time = u ≫ prod.fst)
    (hm : c.full = u ≫ prod.snd ≫ f)
    (eq : (S.strand l).chain (flatOp c.inc) =
      (R.river (R.chartOp _ f)).chain (flatOp u)) :
    c.Oriented := by
  let e : (Unit ⊕ S.Rung) ⊕ S.Wing l ≃ Unit ⊕ S.Full l :=
    (Equiv.sumAssoc ..).trans (Equiv.sumCongr (Equiv.refl _) Shape.fullEquiv)
  have a : c.cut ≫ R.words e = u ≫ R.heading f := by
    rw [cut,aim,z,W,hm,ht]
    refine hom_ext fun A y => funext fun j => ?_
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [Space.comp_app, Ground.words_app]
    rcases i with (_|_) | _ <;> rfl
  have cut : OpenImm c.cut := by
    have := (R.words_open e).mono
    exact OpenImm.of_comp (g := R.words e) (a.symm ▸ hu.comp (R.heading_open hf))
  refine ⟨cut, ?_⟩
  have w : S.loomOp l = _ := R.words_chart e
  change (S.strand l).chain _ = (S.loomOp l).chain _
  rw [eq, R.river_heading hf, w, R.chart_comp (R.heading_open hf) hu,
    R.chart_comp (R.words_open e) cut,a]

theorem jointRawLaw (S : Shape R) : JointRawLaw S where
  oriented _ c _ h eq :=
    c.oriented_of_chart _ h.joint _ Shape.reed_open.2 rfl rfl eq

theorem plumbLaw (S : Shape R) [Good (pt R.k)] [AngleLaw R] : PlumbLaw S where
  oriented x := by
    apply Comb.oriented_of_chart _ _ (Comb.plumb_sound x ∅).raw _ (Shape.reeds_open x) rfl rfl
    rw [Shape.strand,AngleLaw.reeds x]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
