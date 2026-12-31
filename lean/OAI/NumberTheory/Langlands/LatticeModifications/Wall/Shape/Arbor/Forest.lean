module

public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor.Perfume
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor.Tickets
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh
public import OAI.NumberTheory.Langlands.AG.DimAPI
import OAI.NumberTheory.Langlands.AG.Space.External
import OAI.NumberTheory.Langlands.AG.SpaceScheme
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.CoreAffine
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.LatticeModifications.Affine
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar

/-!
# Forest

Assuming the single-bud ticket construction, finish the tile and
budget argument, hence rooting at any flowering level.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor

open Langlands

open Langlands.AG Space _root_.CategoryTheory Hasse
open canopy Cable

variable {R : Roster} {S : Shape R} {X : Space R.k} {G : GD X}
  {l : ℕ} {f : X ⟶ S.atlas l} {F : G.Map (S.gd l) f}
  {n : ℕ} {E : Type} {e : E}
  {t : Stem S} {hl : 1 ≤ (l:ℕ∞)}

/-- On any test lying over a constant-signature locus, the lead
has a reduction of structure group (with virtually-p root data). -/
@[expose] public def Passport (R : Roster) : Prop :=
  ∀ {S : Shape R} {X Y : Space R.k} {G : GD X} {H : GD Y}
    {l : ℕ} {hl : 1 ≤ (l:ℕ∞)} {f : X ⟶ S.atlas l}
    {F : G.Map (S.gd l) f} {g : Y ⟶ X}
    {t : Stem S} (d : Bud hl F t) (q : ∀ e, d.Scent (d.std e))
    (J : H.Map G g) (σ : t.E → Sig d.b t.n),
    (∀ e y, (q e).sig (ptMap g y) = σ e) →
    Nonempty (Ticket d.tall (J.trans F) t)

section
variable [ChartedAPI R.k]

lemma tuple {ι : Type} [fi : Finite ι] {Y : ι → Space R.k}
    (h : ∀ i, Charted (Y i) ∧ IsAffine (Y i)) :
    Charted (Space.pi Y) ∧ IsAffine (Space.pi Y) := by
  induction ι, fi using wide.induction with
  | empty =>
    let e : Space.pi Y ≅ pt R.k :=
      { hom := toPt _
        inv := pi.lift isEmptyElim
        hom_inv_id := pi.hom_ext isEmptyElim
        inv_hom_id := Subsingleton.elim .. }
    exact ⟨.of_iso e (ChartedAPI.PerfectQP_pt R.p).charted, IsAffine.pt.of_iso e.symm⟩
  | step ι ih =>
    let i : ι := Classical.ofNonempty
    let e := asIso (pi.separate Y i)
    obtain ⟨c,a⟩ := ih i (fun j => h j)
    exact ⟨.of_iso e ((h i).1.prod c),
      (IsAffine.of_pullback (prod.isPullback ..) (h i).2 a .pt).of_iso e.symm⟩

variable [CourtyardAPI R.k]

lemma trunk (t : Stem S) (l : ℕ) :
    Charted (t.trunk l) ∧ IsAffine (t.trunk l) := by
  have : Finite {i : ℕ // (0:ℕ∞) ≤ i ∧ (i:ℕ∞) < l} :=
    Finite.of_injective (fun j => (⟨j,by exact_mod_cast j.property.2⟩ : Fin l))
      (fun _ _ h => Subtype.ext (congrArg Fin.val h))
  let Y := jet R.p R.k t.n t.E l
  let := Fintype.ofFinite (jet.Digits t.n t.E 0 l)
  have qp : QP Y := (CourtyardAPI.layout (jet.coord_openImm ..)).1
  have ha : IsAffine Y := jet.isAffine ..
  have := ha.isIso_corePerfection R.p
  let e := asIso (Y.corePerfection R.p)
  exact ⟨.of_iso e (qp.perfection R.p).charted, (ha.perfection _).of_iso e.symm⟩

end

variable [ChartDimAPI R.k] [CourtyardAPI R.k]

lemma base : (S.gd (l:ℕ∞)).TileBase :=
  ⟨(S.atlas_pqp l).charted,
    fun sq hy => ((S.atlasAct l).fresh.base sq hy).1.reduced⟩

variable [AmpleAPI] [GD.ExtractionAPI R.k]

lemma test (pass : Passport R)
    {F : G.Map (S.gd l) f} (hc : F.Cart)
    (hx : Charted X) (ha : IsAffine X) [PerfectLocal R.p X]
    {x : X.Pt} (pr : G.PrincipalPoint x)
    (d : ∀ i : Knots S, Bud hl F (knot i))
    (q : ∀ i e, (d i).Scent ((d i).std e)) :
    ∃ U : Knots S → Set X.Pt, x ∈ ⋂ i, U i ∧
      (∀ i, EPicR.Shade (EPicR.pull F ((knot i).price hl)) (U i)) ∧
      IsQuasiAffine (X.onSet (⋂ i, U i)).space ∧ (G.onSet (⋂ i, U i)).Rich := by
  let U i := ⋂ e, {z | (q i e).sig z = (q i e).sig x}
  let V := ⋂ i, U i
  have mem : x ∈ V := Set.mem_iInter.mpr fun _ => Set.mem_iInter.mpr fun _ => rfl
  have cut (i) : EPicR.Shade _ (U i) := bud_shade (d i) (q i) pr
  let sum := EPicR.Shade.sum cut
  have op := openImm_onSet sum.isOpen
  have cy := hx.openImm op
  have := cy.noetherian
  refine ⟨U, mem, cut,
    ha.isQuasiAffine.ample_one.pull_open op inferInstance, ?_⟩
  let J := G.onSetMap V
  let hl' : 0 < (l:ℕ∞) := zero_lt_one.trans_le hl
  have get (i) : Nonempty (Ticket hl' (J.trans F) (knot i)) :=
    pass (d i) (q i) J (fun e => (q i e).sig x) (fun e y => by
      have a := (range_ptMap_onSet V).subset (Set.mem_range_self y)
      exact Set.mem_iInter.mp (Set.mem_iInter.mp a i) e)
  obtain ⟨y,_⟩ := (range_ptMap_onSet V).symm.subset mem
  have ca : (J.trans F).Cart := sum.stable.cart_onSet.trans hc
  have gr : Charted (grove S l) ∧ IsAffine (grove S l) := tuple fun _ => trunk ..
  change (G.onSet V).Rich
  intro Y H f F'
  exact Ticket.rich (fun i => (get i).some) gr.1 gr.2 (base.pull _ ca cy) ca y F'

variable [Pollen R] [RelPicAPI R.p R.k]

public lemma flush (pass : Passport R)
    (all : ∀ i : Knots S, (knot i).Flowers hl) : Flush S hl where
  base := base
  garden :=
    { rational := fun _ => Stem.rational ..
      test := by
        intro Y H g J hc hy cl y pr
        have ha := cl.affine.isAffine (S.atlas_affine _)
        have := ha.scheme
        have := hy.isPerfect R.p
        have := hc.sq.perfectLocal R.p
        let d := fun i => (all i J).some
        exact test pass hc hy ha pr d fun i e =>
          ((d i).scent ((d i).coat e)).some }
  pays i := Arbor.pays (all i)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor
