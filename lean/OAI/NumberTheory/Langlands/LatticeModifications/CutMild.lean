module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flows
public import OAI.NumberTheory.Langlands.Hasse
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.WallCrop
import OAI.NumberTheory.Langlands.AG.GD.TileRestriction

/-!
# Any terminating cutting system suffices locally for weak membership
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory AG Space GD Wall Sampling

namespace Sampling.Hasse

variable {k : Type} [Field k] {X : Space k} {G : GD X}
  {s : G.Pixel} {L : EPicR G} {r : ℕ} {n : ℤ}

private lemma bill_cut {p s : G.Pixel} (i : p ≤ s) (b : s.gd.Bill)
    (h : ptMap (b.f ≫ s.inc) b.generic ∈ p.set) :
    ∃ a, Bill.push (Pixel.down i) a = b := by
  have through (y) : ptMap (b.f ≫ s.inc) y ∈ p.set :=
    b.principal.range_subset (b.map.trans s.map) p.closed p.stable h (Set.mem_range_self _)
  let a : p.gd.Bill := { b with
    f := p.lift b.reduced through
    map := p.liftMap b.reduced (b.map.trans s.map) through }
  have e : a.map.trans (Pixel.down i) = b.map := by
    have key (x y : Map b.groupoid s.gd b.f) (e : x.arr = y.arr) : x = y := by
      cases x; cases y; cases e; rfl
    apply key
    ext A z
    exact Restrict.Arrow.ext (b.map.src z).symm (b.map.tgt z).symm rfl
  refine ⟨a,?_⟩
  exact congrArg (fun m : Map b.groupoid s.gd b.f => { b with map := m }) e

lemma weak_line_of_cuts {H : Hasse s r}
    (h : H.Proper n) : H.line ∈ s.gd.weak := by
  intro b
  let x := ptMap (b.f ≫ s.inc) b.generic
  have hx : x ∈ s.set := by rw [show x = ptMap s.inc b.pt from ptMap_comp ..]; exact s.mem _
  obtain ⟨j, hj, off⟩ : ∃ j : Fin (r+1), x ∈ (H.step j).set ∧ x ∉ (H.step (j+1 : ℕ)).set := by
    by_contra! d
    have all (i) (hi : i ≤ r+1) : x ∈ (H.step i).set := by
      induction i with
      | zero => rwa [h.start]
      | succ i ih => exact d ⟨i,hi⟩ (ih (by omega))
    simpa [h.last] using all _ le_rfl
  obtain ⟨a, rfl⟩ := bill_cut (H.sub j) b hj
  rw [Bill.push_eval, ← H.cut_line j]
  have lit : a.pt ∈ (H.sec j).nonvanishing := by
    change ptMap (a.f ≫ (H.step j).inc) a.generic ∉ _ at off
    rw [ptMap_comp] at off
    change a.pt ∉ ptMap (H.step j).inc ⁻¹' _ at off
    rwa [h.zero j, (H.sec j).zeroSet_eq, Set.notMem_compl_iff] at off
  have v := weakAt_of_section _ _ (H.invariant j) lit
  have w := PointedCone.smul_mem ((H.step j).gd.weakAt a.pt) h.pos.le v
  exact w a rfl

lemma weak_line_closed {E : Type*} [TopologicalSpace E] {f : E → EPicR G} (p : Pattern f) :
    IsClosed {x | f x ∈ G.weak} := by
  simp only [mem_weak, Set.ofPred_forall]
  exact isClosed_iInter fun b => isClosed_le continuous_const (p.map b.eval).continuous

lemma weakAt_of_pixel (h : EPicR.pull s.map L ∈ s.gd.weak) :
    ∀ x ∈ s.set, L ∈ G.weakAt x := by
  rw [← s.range]
  rintro _ ⟨u,rfl⟩
  exact (weakAt_red_iff s.stable s.closed u L).mp (mem_weak_iff.mp h u)

lemma Proper.weakAt {H : Hasse s r}
    (h : H.Proper n) (eq : H.line = EPicR.pull s.map L)
    {x} (hx : x ∈ s.set) : L ∈ G.weakAt x := by
  exact weakAt_of_pixel (eq ▸ weak_line_of_cuts h) x hx

end Sampling.Hasse

namespace Wall.Farm

variable {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O}
  {t : M.param.Touch} {L : EPicR M.special.gd} {s : M.special.gd.Pixel}

lemma mild_patch
    (closed : ClosedImm M.spIncl)
    (center : ∃ x ∈ s.set, ptMap M.spIncl x = t.center)
    (cost : ∀ x ∈ s.set, L ∈ M.special.gd.weakAt x) : Mild t L := by
  obtain ⟨x,hx,e⟩ := center
  intro y sp
  rw [← e] at sp
  exact cost y ((closed.pt.isInducing.specializes_iff.mp sp).mem_closed s.closed hx)

lemma mild_cut {r n} {H : Hasse s r}
    (closed : ClosedImm M.spIncl)
    (center : ∃ x ∈ s.set, ptMap M.spIncl x = t.center)
    (h : H.Proper n)
    (eq : H.line = EPicR.pull s.map L) : Mild t L :=
  mild_patch closed center fun _ hx => h.weakAt eq hx

end Wall.Farm
end OAI.NumberTheory.Langlands.LatticeModifications
