module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Cart
public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Barge
import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Balance
import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Hoist
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FusingTender
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-! # Freight

Pass from signed rate to packet price by testing picks and summing
with weights `rank(aux) * marker unit`.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fissure
open PIT Supply Filter
open scoped Topology

variable {I : Type} {M : Machine I} {p : Lamps M}
variable {s : PIT.Station I} {w : Qty} {slots : Finset ℕ} {P Q : Plate p}
variable {a : Batch M.N}

/-- Joint and unary receipts. -/
private structure Poll (M : Machine I) (i : I) where
  x : Entry M i
  y : Slip M i
  tag : Supply.Marker

private def loss (s : PIT.Station I) (P Q : Plate p) (rev : Bool) (i : I) (t : Poll M i) :=
  miss rev (p i) (P.signed i t.x.crowd t.y) (t.x.desk Q) / (s.s i).unit t.tag

variable {r : Receipts M a} {z : ∀ i, (a i).idx → Entry M i}
variable {L : ∀ i, Sb (glow p a i)}

private theorem low
    (paid : Single s w slots P Q) (stock : Stock s p slots)
    {m : Stamping a} (h : Floats s w m) (hi : ∀ i j, (m i j).low = false)
    (valid : Receipts.Valid s.U r)
    (man : ∀ᶠ i in s.U.f, Manifest slots Q (z i) (L i))
    (rev : Bool) :
    Minute s.U (fun i j => loss s P Q rev i ⟨z i j,r i j,m i j⟩) := by
  refine Low.select (U := s.U) (c := 0) (X := Poll M) (J := fun i => (a i).idx)
    (fun i j => ⟨z i j,r i j,m i j⟩) (loss s P Q rev) ?_ ?_
  · intro t pick d pos
    have q : ∀ᶠ i in s.U.f,
        (∃ j, (a.words i j,m i j) = ((t i).x.crowd,(t i).tag)) ∧
        (t i).tag.low = false ∧ Allocated slots (t i).x.a (t i).x.b ∧
        (t i).y.Valid (t i).x.crowd ∧ (t i).x.receipt.Valid (t i).x.a := by
      filter_upwards [pick,man,valid] with i ⟨j,e⟩ u v
      rw [←e]
      obtain ⟨k,_⟩ := u.2
      have b := v j
      rw [word_of (k j)] at b
      exact ⟨⟨j,Prod.ext (word_of (k j)) rfl⟩,hi i j,(u.1 j).1,b,(u.1 j).2⟩
    obtain ⟨mark,sp⟩ := h.roll stock.aboard.toAdjusted _ _ (q.mono fun _ => And.left)
    have g := paid (fun i => (t i).x.a) (fun i => (t i).x.b) _
      ⟨mark,sp,q.mono fun _ x => x.2.1,q.mono fun _ x => x.2.2.1⟩ _ _
      (q.mono fun _ x => x.2.2.2.1) (q.mono fun _ x => x.2.2.2.2)
    have k : Tendsto (fun i => loss s P Q rev i (t i)) s.U.f (𝓝 0) := by
      cases rev
      · exact g.1
      · exact g.2
    exact k.eventually (ge_mem_nhds pos)
  · intro i
    let zero : Slip M i := ⟨∅,∅,0⟩
    exact ⟨⟨⟨∅,∅,zero⟩,zero,default⟩⟩

public theorem Single.freight
    (paid : Single s w slots P Q) (stock : Stock s p slots)
    (h : Swarm s w a) (reg : ∀ᶠ i in s.U.f, (a.use i).Regular)
    (valid : Receipts.Valid s.U r)
    (man : ∀ᶠ i in s.U.f, Manifest slots Q (z i) (L i)) :
    Matches s p (P.claim r) L := by
  obtain ⟨m,f,hi⟩ := hoist h reg
  suffices ∀ rev, Tendsto (fun i => miss rev (p i) (P.claim r i) (L i)) s.U.f (𝓝 0) from
    ⟨this false,this true⟩
  intro rev
  refine Tender.minute ⟨f.bound,?_⟩ ?_ (low paid stock f hi valid man rev)
  · filter_upwards [man] with i u
    refine ⟨fun j => (M.bench i).rank ((a i).term j).aux * (s.s i).unit (m i j),
      fun j => mul_nonneg ((M.bench i).rank_nonneg _) ((s.s i).unit_pos _).le, rfl, ?_⟩
    refine (u.balance P (stock.aboard.full i) (r i) rev).trans ?_
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [loss]
    rw [mul_comm _ ((s.s i).unit (m i j)), ←mul_assoc, div_mul_cancel₀ _ ((s.s i).unit_pos _).ne']
  · intro i
    cases rev <;> exact (p i).gap_nonneg ..

end OAI.NumberTheory.Langlands.LatticeModifications.Fissure
