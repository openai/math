module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Cart
public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Mercy
import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Conveyor
import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Freight
import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Idlers
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Offset
import OAI.NumberTheory.Langlands.LatticeModifications.MulLaw

/-! # The crossing manifest

Expand on pairs of ferry generators, through the two amplifications.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fissure
open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I} {p : Lamps M} {i : I}

section
variable (a b : Pkt (M.N i) Grade) (rev : Bool)
variable (Q : Plate p) (r : a.idx → Slip M i)

private def item (j : a.idx) (k : b.idx) :=
  ((p i).eval.map (M.into i a j ⊗ₐ M.into i b k ≫ₐ ferrule M i a b rev)).push
    ((p i).wr (Q.atom i (a.term j) (r j)) (M.base i (b.term k)))

private theorem expand (br : (p i).Bright) :
    ((p i).eval.map (ferrule M i a b rev)).push
      ((p i).wr (Q.packet i a r) (M.wire i b)) =
      Finset.univ.sup (fun j => Finset.univ.sup (item a b rev Q r j)) := by
  rw [Plate.packet, br.wr_finset, push_sup]
  apply Finset.sup_congr rfl
  intro j _
  have z : (p i).wr (Q.atom i (a.term j) (r j)) (M.wire i b) =
      Finset.univ.sup (fun k => ((p i).eval.map (_ ◁ₐ M.into i b k)).push
        ((p i).wr (Q.atom i (a.term j) (r j)) (M.base i (b.term k)))) :=
    wr_bipro br _ (fun k => M.base i (b.term k))
  rw [amplify_push br, z, push_sup, push_sup]
  apply Finset.sup_congr rfl
  intro k _
  simp only [←Mor.seq_push, ←AF.map_seq, tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid]
  rfl

private theorem deliver (br : (p i).Bright)
    (j : a.idx) (k : b.idx) (z : Entry M i)
    (ha : deg z.a = (a.term j).g) (hb : deg z.b = (b.term k).g)
    (d : Disjoint z.a z.b) (eq : z.receipt = r j)
    (hc : deg z.crowd = ((ferry a b rev).term (aisle a b rev (j,k))).g) :
    item a b rev Q r j k =
      ((p i).eval.map (M.into i _ (aisle a b rev (j,k)))).push (z.offer Q _ hc) := by
  rw [item, ←eq]
  cases rev
  · rw [ferrule, M.into_mult, AF.map_seq,Mor.seq_push]
    exact congrArg _ (conveyor (a.term j) (b.term k) false br Q z d ha hb hc)
  · rw [ferrule, ←Mor.seq_assoc, tBraid_nat, Mor.seq_assoc, M.into_mult, ←Mor.seq_assoc,
      AF.map_seq,Mor.seq_push]
    exact congrArg _ (conveyor (a.term j) (b.term k) true br Q z d ha hb hc)

private def pid (j : a.idx) (k : b.idx) : Entry M i :=
  ⟨word (a.term j), word (b.term k), r j⟩

private def list (l : (ferry a b rev).idx) : Entry M i :=
  pid a b r ((aisle a b rev).symm l).1 ((aisle a b rev).symm l).2

private theorem manifest {slots} (br : (p i).Bright)
    (ha : ∀ j, deg (word (a.term j)) = (a.term j).g)
    (hb : ∀ k, deg (word (b.term k)) = (b.term k).g)
    (hr : ∀ j, (r j).Valid (word (a.term j)))
    (alloc : ∀ j k, Allocated slots (word (a.term j)) (word (b.term k))) :
    Manifest slots Q (list a b rev r)
      (((p i).eval.map (ferrule M i a b rev)).push ((p i).wr (Q.packet i a r) (M.wire i b))) := by
  let z := list a b rev r
  let h := aisle a b rev
  have eq j k : z (h (j,k)) = pid a b r j k := by
    simp only [z, h, list, Equiv.symm_apply_apply]
  have hc (l) : deg (z l).crowd = ((ferry a b rev).term l).g := by
    obtain ⟨⟨j,k⟩,rfl⟩ := h.surjective l
    rw [eq]
    change deg (word (a.term j) ∪ word (b.term k)) = _
    rw [deg_union (alloc j k).disjoint,ha,hb]
    cases rev
    · rfl
    · exact add_comm ..
  refine ⟨fun _ => ⟨alloc ..,hr _⟩,hc,?_⟩
  rw [expand a b rev Q r br]
  apply eq_of_forall_ge_iff
  intro t
  simp only [Finset.sup_le_iff,Finset.mem_univ,true_implies]
  conv => rhs; rw [←h.forall_congr_right, Prod.forall]
  refine forall_congr' fun j => forall_congr' fun k => ?_
  rw [deliver a b rev Q r br j k (z (h (j,k))) (by rw [eq]; exact ha j)
    (by rw [eq]; exact hb k) (alloc _ _).disjoint (by rw [eq]; rfl) (hc _)]

end

public theorem Single.mercy {s : PIT.Station I} {w} {slots} {P Q : Plate p}
    (paid : Single s w slots P Q) (stock : Stock s p slots) : Mercy s w slots P Q := by
  intro a b rev h r t rr tt
  refine paid.freight (z := fun i => list (a i) (b i) rev (t i))
    stock h.swarm h.reg rr ?_
  filter_upwards [h.clean,h.other,h.alloc,tt] with i x y e v
  exact manifest _ _ rev Q _ (stock.aboard.full i).bright x y v
    (fun j k => e.mono (a.subset_use i j) (b.subset_use i k))

end OAI.NumberTheory.Langlands.LatticeModifications.Fissure
