module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Wake
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Backwash
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.QC.Sec.FunctionLocus

/-!
# Tight Wake

Finiteness here and in the comparison means in perfect geometry:
integral between perfect-QP spaces.
-/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space QC

variable {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y}

lemma UniversallyClosed.integralMap_of_pull [AmpleAPI] (h : UniversallyClosed f)
    {L : Line Y} (hL : RelAmple f (L.pull f)) : IntegralMap f := by
  have a : RelAmple f (.one X) :=
    (hL.mul_pull L.dual).of_iso (tensorComm _ _ ≪≫ (L.pull f).evalIso)
  let s : (unit X).Sec := 1
  let i := s.away.lift (𝟙 X) (fun x => (s.away_mem_function x).mpr isUnit_one)
  have : IsIso i := ⟨_, show i ≫ s.away.ι = _ from rfl, rfl⟩
  exact h.integralMap ((Affine.of_isIso i).comp (a.affine_away h s))


end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Wake
open AG Space

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {A : Ordnance S} {M : Model (Layer.plain S 1) A.T}
  {B : Ordnance r.dst} {l l' m : ℕ} [NeZero l]
  {p : r.Roll A M B l l'}
  {e : r.Hot → EStamp M.gd} {k : S.Fits m l} {k' : r.dst.Fits m l'}
  (w : p.Wake e k k')

variable [ChartedAPI R.k]

private lemma sep (a : r.Reeds) : Separated (pb.snd r.flow (r.streams k)) := by
  have := (a.size k).1.qcSepScheme
  exact Separated.of_comp (g := toPt _) QcSepScheme.separated

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]

theorem proper (a : r.Reeds) (v : p.spool.Reflux) : PQPProper w.map :=
  ⟨v.surface.rep (a.size k).1.charted _,
    Separated.of_comp (g := pb.snd ..) v.base_prop.separated,
    UniversallyClosed.of_comp v.base_prop.universallyClosed (sep (k := k) a)⟩

theorem tight_joint [AmpleAPI] (a : r.Reeds) (v : p.spool.Reflux) (s : Finset r.Hot)
    (L : ELine M.gd) (eq : L.cls = ∑ z ∈ s, (e z).L.cls) (amp : RelAmple M.map L.val) :
    IntegralMap w.map := by
  let f := p.spool.spIncl ≫ p.back.map
  let c (z : r.Hot) : QC.Line (r.basin k) := z.cipher.L.pull (pb.fst .. ≫ pi.π _ z)
  let x := ∑ z ∈ s, (c z).cls
  refine (w.proper a v).universallyClosed.integralMap_of_pull (L := x.rep)
    (RelAmple.of_comp ?_ (sep (k := k) a))
  have cls : (L.val.pull f).cls = (x.rep.pull w.map).cls := by
    rw [← Pic.pull_cls, ← Pic.pull_cls, Pic.cls_rep]
    change (Pic.pull f) (EPic.forget _ L.cls) = (Pic.pull w.map) (∑ z ∈ s, (c z).cls)
    rw [eq, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    obtain ⟨i, _⟩ := w.scent z
    exact QC.Line.cls_eq i.symm
  obtain ⟨i⟩ := (QC.Line.cls_eq_iff ..).mp cls
  obtain ⟨_, sq⟩ := Model.special_over_plain p.spool
  exact ((amp.base (M.spool_square p.one_le)).base sq).of_iso i

theorem tight [AmpleAPI] (a : r.Reeds) (v : p.spool.Reflux)
    (z : r.Hot) (amp : RelAmple M.map (e z).stamp.L) :
    IntegralMap w.map :=
  w.tight_joint a v {z} (e z).L (by rw [Finset.sum_singleton]) amp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Wake
