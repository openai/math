module

public import OAI.NumberTheory.Langlands.LatticeModifications.Grades
public import OAI.NumberTheory.Langlands.AG.GD.Effective
import OAI.NumberTheory.Langlands.LatticeModifications.Realize
import OAI.NumberTheory.Langlands.AG.QC.Spec
import OAI.NumberTheory.Langlands.AG.PairDesc

/-! # Effectivity for level one -/

public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.isoJet
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E]
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]

omit [Finite E] in
variable (p k n E) in
lemma realizeQ (A : CommAlgCat.{0} k) [PerfectRing A p] (N : E → QC (Spec A))
    (h : ∀ i, (N i).HasRank n) :
    ∃ y : Spec A ⟶ latSpace p k n E, ∀ i, Nonempty (N i ≅ (QC.pull y).obj (Q p k n i)) := by
  choose L f hf using fun i => Realize.residue p (h i (𝟙 A))
  let x : latSpace p k n E A := fun i => (L i).pt
  refine ⟨ofPoint x, fun i => ⟨(QC.specEv A).preimageIso ?_⟩⟩
  exact ((hf i).compare (lat.isBC_residue
    ((congrFun ((latSpace ..).map_id x) i).symm))).toModuleIso


instance {l : ℕ∞} : Zariski (gd p k n E l).arr :=
  inferInstanceAs (Zariski (isoJet p k n E l))

lemma edge_map_of_oneAct {x y : latSpace p k n E A} {x' y' : latSpace p k n E B}
    {a a'} (φ : A ⟶ B) (h : (gd p k n E 1).Edge a x y)
    (h' : (gd p k n E 1).Edge a' x' y')
    (ex : (latSpace p k n E).map φ x = x') (ey : (latSpace p k n E).map φ y = y')
    (hf : ∀ i v,
      oneAct i h' ((Q p k n i).map φ ex v) = (Q p k n i).map φ ey (oneAct i h v)) :
    a' = (gd p k n E 1).arr.map φ a := by
  subst x'; subst y'
  apply edge_eq_of_oneAct h' (h.map φ)
  intro i
  apply LinearEquiv.toLinearMap_injective
  refine ((Q p k n i).isBC φ (x := x) rfl).ext fun v => (hf i v).trans ?_
  exact oneAct_map i φ h _ rfl rfl rfl v

private lemma edge_comp_of_oneAct {x y z z' : latSpace p k n E A}
    {a b c} (ha : (gd p k n E 1).Edge a x y)
    (hb : (gd p k n E 1).Edge b y z') (hc : (gd p k n E 1).Edge c x z) (e : z = z')
    (hf : ∀ i v, oneAct i hb (oneAct i ha v) = (Q p k n i).move e (oneAct i hc v)) :
    (gd p k n E 1).comp a b (ha.link hb) = c := by
  subst z'
  exact edge_eq_of_oneAct (ha.comp hb) hc fun i =>
    LinearEquiv.ext fun v => (oneAct_comp i ha hb v).trans (hf i v)


variable (p k n E) in
lemma effective_one : GD.Effective p (gd p k n E 1) := by
  intro A _ U _ c hc f M
  let R (i : E) := (EQC.pull M).obj (eqQ p k n i)
  let D i := (EQC.PairDesc.exists hc (R i)).some
  have hr i : (D i).N.HasRank n :=
    (D i).rank hc (((lat.hasRank_red ..).pull (pi.π (fun _ => lat p k n) i)).pull f)
  obtain ⟨y,hy⟩ := realizeQ p k n E A _ hr
  let Y (i : E) := (QC.pull y).obj (Q p k n i)
  let j (i : E) := (hy i).some
  let J (i : E) : (R i).val ≅ (QC.pull c).obj (Y i) :=
    (D i).iso ≪≫ (QC.pull c).mapIso (j i)
  have d {B} (u v : U B) (e) (i : E) (m) :
      (J i).hom.app v ((R i).act (GD.pair_edge u v e) m) =
      (Q p k n i).move (congrArg y.app e) ((J i).hom.app u m) := by
    change (j i).hom.app (c.app v) ((D i).iso.hom.app v _) = _
    erw [(D i).act, QC.Hom.app_move,QC.pull_move]
    rfl
  choose a ha e using fun (B : CommAlgCat.{0} k) [PerfectRing B p] (u : U B) =>
    exists_oneAct (x := f.app u) (y := y.app (c.app u)) (fun i => QC.appEquiv (J i) u)
  refine ⟨y, GD.Hub.ofPerfect M p (fun u => a _ u) (fun u => ha _ u) ?_ ?_⟩
  · intro B B' _ _ φ u
    refine edge_map_of_oneAct φ (ha _ u) (ha _ _) (f.naturality ..).symm
      ((c ≫ y).naturality ..).symm ?_
    intro i v
    rw [e,e]
    exact (J i).hom.naturality φ rfl v
  · intro B _ u v h
    refine edge_comp_of_oneAct (M.cross_edge u v h) (ha _ v) (ha _ u) (congrArg y.app h) ?_
    intro i m
    rw [e B v i,e B u i]
    have t : oneAct i (M.cross_edge u v h) m = (R i).act (GD.pair_edge u v h) m :=
      DFunLike.congr_fun (eqQ_act i (M.cross_edge u v h)).symm m
    rw [t]
    exact d u v h i m

end OAI.NumberTheory.Langlands.LatticeModifications.isoJet
