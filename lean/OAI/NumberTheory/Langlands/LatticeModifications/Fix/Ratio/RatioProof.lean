module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Ratio.Ratios
public import OAI.NumberTheory.Langlands.LatticeModifications.ClassFormula
public import OAI.NumberTheory.Langlands.LatticeModifications.PanelNormalization.Panel
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.NumberTheory.Langlands.AG.GrassExpansion
import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Ratio.RatioGrid
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Probe
import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Orient
import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Multi

/-!
# Localization of terms in the two-step recipe

Fixed labels lift. With the two gap line weights, iterate the rectangular
expansion and the initial one-step expansion. Push to the incidence, then
use the correspondence localization formula.
-/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fix.Ratio
open AG Space Step Corr

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p]
    {n : ℕ} {E : Type} [Finite E]
    [ChowBM K] [Biv (Space K)] [Orientation K]
    [ChainOrientation p K n E]
    {L : Type 1} [Field L] {φ : A (torus p K n E) →+* L} {ι : Frac n E ℚ →+* L}
    {x y : Step n E} (hx : x.rank = 1) (hy : y.rank = 1) (hf : x.factor = y.factor)
    {t : Bool}

section

variable [Grass.API] [ChowModelAPI K] [ProjChowAPI K] [ChernAPI K]

lemma stage {X Y : Space K} [Zariski Y] {r : ℕ} {f : X ⟶ Y} {α : Op f} {M : QC X}
    (h : Recipe.OrdinaryPB p r f α M) :
    M.IsBundle ∧ Op.ProjLaw α (chern M 1) r := by
  obtain ⟨_, -, -, -, V, hv, g, e, pe, -, eqn, iso⟩ := h
  have : Zariski (Grass V 1) := (Grass.representable_π ..).relZariski.dom
  constructor
  · intro _ x
    exact (((Grass.hasRank_Q ..).pull g).isBundle x).equiv (QC.appEquiv iso.some.symm x)
  · rw [← CrossProof.pull_chern (Grass.hasRank_Q ..) iso]
    refine CrossProof.proj_back pe.bequiv e ?_
    rw [eqn]
    exact projLaw hv
end

variable [ProperCancel (Space K)] [ChainOrientationLaws p K n E]
    [Grass.API] [ChowModelAPI K] [ProjChowAPI K] [FlatBasic K]
    [GrassExpansionAPI K] [PanelNormalization p K n E]
    [CorrMatrix p K n E]

lemma start (F : ClassFormula φ ι) :
    Op.Ticket φ (ChainOrientation.step x) (input p K n E)
      (fun i => fixedChain p K (Idxs.singleton _ (mark hx i)))
      (fun i => (ι (full x i))⁻¹) := by
  let e := (Equiv.ofBijective _ (mark_bijective hx)).trans (Idxs.singleton x)
  rw [← chain.orient_singleton]
  obtain ⟨_,_,_,Q⟩ := obtain_pb (chain.src p K [x]) (input p K n E)
  choose t w d using fun a => Q.exists_lift (fixedChain p K a) (𝟙 _)
    (by rw [fixedChain_src, Category.id_comp])
  refine ⟨(chain.src_proper ..).rep,_,_,_,Q,t ∘ e,fun _ => d _,fun _ => w _,?_⟩
  refine (multi_fixed Q d w F.chern).reindex e.symm ?_ ?_
  · intro a; rw [Function.comp_apply, e.apply_symm_apply]
  · intro a
    obtain ⟨i, rfl⟩ := e.surjective a
    rw [e.symm_apply_apply]
    change (ι (total _ (Idxs.singleton x (mark hx i))))⁻¹ = _
    rw [total_singleton, factor_mark]

variable [ChernAPI K] (F : ClassFormula φ ι)
include F

lemma grid
    {X Y : Space K} {f : Y ⟶ chain p K [x]} {g : X ⟶ Y}
    {α : Op f} {β : Op g} {M : QC Y} {j : X ⟶ pair p K [x,y] [y,x]}
    (ej : j ≫ Recipe.rs .. = g ≫ f)
    (ha : Recipe.OrdinaryPB p (width x y t) f α M)
    (hb : Recipe.OrdinaryPB p (width x y (!t) + 1) g β
      ((QC.pull j).obj (Recipe.line p K x y (!t))))
    (hm : (QC.pull j).obj (Recipe.line p K x y t) ≅ (QC.pull g).obj M)
    {z : Slot x y t → (torus p K n E ⟶ X)}
    (hz : ∀ s, z s ≫ j = s.place p K hx hy hf) :
    Op.Ticket φ (((ChainOrientation.step x).thenOp α).thenOp β)
      (input p K n E) z (fun s => ι (s.cost⁻¹)) := by
  have : Zariski Y := ha.1
  obtain ⟨b,a⟩ := stage ha
  have b' := (stage hb).2
  have corners (s : Slot x y t) :
      z s ≫ g ≫ f = fixedChain p K (Idxs.singleton _ (mark hx s.i)) := by
    rw [← ej, ← Category.assoc, hz, Slot.place_rs]
  have ca (s : Slot x y t) :
      φ (A.pull (z s ≫ g) (chern M 1)) = ι (weight y s.a) := by
    rw [A.pull_comp, ← chern_pull b, chern_iso (b.pull g) hm.symm,
      chern_pull ((CrossProof.line_rank ..).isBundle), ← A.pull_comp, hz,
      CrossProof.slot_gap hy F, Slot.col_main]
  have cb (s : Slot x y t) :
      φ (A.pull (z s) (chern ((QC.pull j).obj (Recipe.line p K x y (!t))) 1)) =
        ι (weight y s.b) := by
    rw [chern_pull ((CrossProof.line_rank ..).isBundle), ← A.pull_comp, hz,
      CrossProof.slot_gap hy F, Slot.col_other]
  have wing (i) := Op.Ticket.rectangle a b' (center_card x y t i)
    (t := fun c => fiber x y t i c) (fun c => fiber_card x y t c.2)
    (ι.injective.comp (weight_injective y))
    (x := fixedChain p K (Idxs.singleton _ (mark hx i)))
    (fun c => corners ⟨i,c⟩) (fun c => ca ⟨i,c⟩) (fun c => cb ⟨i,c⟩)
  unfold Op.thenOp
  rw [Op.assoc _ _ _ (start hx F).rep a.proper.rep b'.proper.rep _ _ rfl (Category.assoc ..)]
  convert! (start hx F).comp (b'.proper.rep.comp a.proper.rep) wing using 1
  funext s
  rw [Slot.cost, map_inv₀, map_mul, mul_inv]
  simp only [basePrice, diffs, map_mul, map_prod, map_sub, Function.comp_apply]

variable [PairProper p K n E]

lemma ticket {c : Corr p K [x,y] [y,x]}
    (h : Recipe.Term c (cut y t) t (width x y t) (width x y (!t) + 1)) :
    Op.Ticket φ (rel c) (input p K n E)
      (fun s : Slot x y t => s.place p K hx hy hf) (fun s => ι (s.cost⁻¹)) := by
  obtain ⟨Y,X,f,g,α,β,M,j,ej,e,ha,hb,⟨hm⟩,cuts,pj,hc⟩ := h
  have : Zariski X := hb.1
  choose z hz using fun s : Slot x y t => s.lifts p K hx hy hf cuts
  rw [hc, ← show (fun s => z s ≫ j) = _ from funext hz]
  exact (grid hx hy hf F ej ha hb hm hz).post pj
    ((pair.fst_proper ..).rep.comp (chain.src_proper ..).rep) e


include hf in
lemma eval {c : Corr p K [x,y] [y,x]}
    (hc : c.HasDegree 0)
    (h : Recipe.Term c (cut y t) t (width x y t) (width x y (!t) + 1))
    (i j k l : Fin n) :
    loc c (path hy hx k l) (path hx hy i j) = entry x y t i j k l := by
  obtain ⟨_,_,_,_,_,_,e,he⟩ := (ticket hx hy hf F h).exists_chart
  apply ι.injective
  rw [F.by_expansion hc he (fun s => path hx hy s.i s.j) (fun s => path hy hx s.k s.l)
      (by intro s; rw [← Category.assoc, e, Slot.place_fst])
      (by intro s; rw [← Category.assoc, e, Slot.place_snd]), entry_eq_sum, path_total,
    map_mul _ (_ * _), map_sum]
  simp only [path_eq, apply_ite ι, map_zero]

variable (p K n E)
omit F in
public theorem ledger [MatrixFormula p K n E] : Ledger p K n E := by
  obtain ⟨_, _, _, _, t⟩ := MatrixFormula.exists_formula (p := p) (k := K) (n := n) (E := E)
  exact ⟨fun h k e _ => eval h k e t⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fix.Ratio
