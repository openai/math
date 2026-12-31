module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.PortLaw
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.Diagonal

/-!
# Port law closure
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shipyard

open Langlands

variable {k : Type} [Field k] {X Y Z W : Space k} {f : Y ⟶ X} {g : Z ⟶ Y}
    {t : Z ⟶ X} {a : W ⟶ Y} {b : W ⟶ Z}

lemma branch_iso (f : Y ⟶ X) [IsIso f] : Branch f :=
  ⟨.of_isIso _, .of_isIso _⟩

lemma branch_base (hf : Branch f) (pb : IsPullback a b f t) : Branch b :=
  ⟨hf.finiteMap.base pb,Diag.base _ hf.diagonal pb⟩

lemma branch_comp (hg : Branch g) (hf : Branch f) : Branch (g ≫ f) :=
  ⟨hg.finiteMap.comp hf.finiteMap,Diag.comp _ hg.diagonal hf.diagonal⟩

variable [ChartedAPI k]

abbrev Wraps (f : Y ⟶ X) := FiniteMap f ∧ Etale f ∧ Function.Surjective (ptMap f)

lemma wraps_base (hf : Wraps f) (pb : IsPullback a b f t) : Wraps b :=
  ⟨hf.1.base pb, ChartedAPI.etale_base hf.2.1 pb, fun z => by
    obtain ⟨y,e⟩ := hf.2.2 (ptMap t z)
    obtain ⟨w,_,hw⟩ := pb.exists_pt _ _ e; exact ⟨w,hw⟩⟩

lemma wraps_iso (f : Y ⟶ X) [IsIso f] : Wraps f :=
  ⟨.of_isIso _, ChartedAPI.etale_isIso _, fun x =>
    ⟨ptMap (inv f) x, by rw [← ptMap_comp,IsIso.inv_hom_id,ptMap_id]⟩⟩

lemma wraps_comp (hg : Wraps g) (hf : Wraps f) : Wraps (g ≫ f) :=
  ⟨hg.1.comp hf.1,ChartedAPI.etale_comp hg.2.1 hf.2.1,
    by rw [ptMap_comp']; exact hf.2.2.comp hg.2.2⟩
end Shipyard
open Shipyard

namespace Shape
variable {R : Roster} (S : Shape R) [MarkerAPI R.p R.k R.n R.E]
    {a t t' : ℕ} {m : ℕ∞} {Y : Space R.k} {f : Y ⟶ S.poles}

lemma shore_branch (r : S.PortRange a t m) (hf : S.WithinCores f a)
    (b : Branch hf.lift) : Branch (S.shore t m f) := by
  rw [← S.portBase_shore _ _ _ hf.lift_incl]
  apply branch_comp (branch_base b (S.portBase_pb ..).flip)
  change Branch (S.shore _ _ (S.hallMap (S.coreSlots _)))
  rw [← S.quay_project]
  exact branch_comp (branch_iso _) (S.hall_stable _ branch_iso branch_comp branch_base
    (fun i => MarkerAPI.piece_branch (r i)))

variable [ChartedAPI R.k]

lemma port_wraps (r : S.PortRange a t m) (r' : S.PortRange a t' m)
    (hf : S.WithinCores f a) (h : (t : ℕ∞) ≤ t') :
    Wraps (S.lowerPort h (le_refl m) f) := by
  refine wraps_base ?_ (S.portBase_lower_pb _ hf.lift_incl h (le_refl m))
  change Wraps (S.lowerPort h _ (S.hallMap (S.coreSlots a)))

  refine wraps_base ?_ (.of_horiz_isIso ⟨(S.lowerPort_quay t m _ h le_rfl).symm⟩)
  exact S.hall_stable _ wraps_iso wraps_comp wraps_base
    (fun i => MarkerAPI.refine marked.mapsBounded_piece (r' i) (r i) h)

lemma prove_portLaw [RoadAPI S] : S.PortLaw where
  shore := S.shore_branch
  ship r hf b := branch_base (S.shore_branch r hf b) (pb.isPullback ..)
  lease r hf b _ := branch_base (S.shore_branch r hf b) (pb.isPullback ..)
  refine r r' hf _ ht := wraps_base (S.port_wraps r r' hf ht) (S.leaseMap_portMap_pb ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
