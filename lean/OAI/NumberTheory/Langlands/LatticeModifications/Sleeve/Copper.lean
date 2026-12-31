module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.MixerPay
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Plays
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Slot
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Air
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pocket
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire

/-!
# Paying an edge from ordinary pennies
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Payroll Cuisine

variable {I : Type} {M : Machine I} {s : PIT.Station I} {p : Lamps M}
    {P Q : Plate p} {x y : Qty}

section
variable [Serre.Available.{0}]

/-- No dependence on choice of receipts in the current swarm. -/
def Trusted (s : PIT.Station I) (P : Plate p) (a : Batch M.N) :=
  ∀ u v : Receipts M a, Receipts.Valid s.U u → Receipts.Valid s.U v →
    P.airClaim s u ≤ P.airClaim s v

lemma trusted {a : Batch M.N} (g : Tight s x x P P) (h : Swarm s x a) :
    Trusted s P a := by
  let f : Tape M a a := fun _ => Mat.id _ _ _
  have i : f.airMap s p = aid _ := by
    have id j : f.map p j = aid _ := by
      unfold Tape.map
      change (p j).eye.map (M.fire j (Mat.id _ _ _)) = _
      rw [Machine.fire_id]
      exact (p j).eye.map_aid _
    rw [Tape.airMap,funext id,Fuse.map_aid]
  intro u v vu vv
  have l := (f.sends_iff_air ..).mp (g h h f) u v vu vv
  rwa [i,Mor.aid_push] at l

lemma sends_trust {a b : Batch M.N} {f : Tape M a b}
    (t : Trusted s P a) (u : Trusted s Q b)
    {A : Receipts M a} {B : Receipts M b}
    (x : Receipts.Valid s.U A) (y : Receipts.Valid s.U B)
    (h : Subtle s p (fun i => (f.map p i).push (P.claim A i)) (Q.claim B)) :
    f.Sends s P Q := by
  rw [subtle_iff_air,Fuse.cut_push] at h
  rw [Tape.sends_iff_air]
  intro z w i j
  have eq : P.airClaim s z = P.airClaim s A := le_antisymm (t _ _ i x) (t _ _ x i)
  rw [eq]
  exact h.trans (u _ _ y j)

end

variable {A B Y : I → Tokens} {G E : Battery M}
    {f : StepOp Y G} {m : I → Marker} {c : ℝ}

private lemma spin (i : I) (z w) :
    (Op.ofStep f).spin p i z w = f.spin p i z w := by
  simp only [Op.spin,Op.act,Op.ofStep,Op.val,StepOp.spin,StepOp.act,
    Active.wl_passive,← AF.map_seq,Bench.Eye.map_passive]
  rfl

private lemma penny (i : I) (z) :
    P.signed i z (Slip.penny _ _ z) = P.cut i z := by
  rw [Plate.signed,Slip.penny_map]
  change ((p i).eye.map (aid ((M.bench i).F (M.V i z)))).push (P.cut i z) = _
  rw [Bench.Eye.map_aid,Mor.aid_push]

private lemma pennies (g : Slot s A m x E c) :
    Receipts.Valid s.U (M := M) (p := Batch.word A E) (fun i _ => Slip.penny _ _ (A i)) := by
  filter_upwards [g.lit.plain] with i hi j
  simpa only [Batch.word_term] using (Slip.penny_valid (M := M) (i := i) hi)

lemma Slot.postage (g : Slot s A m x E c) :
    ∃ r : Receipts M (Batch.word A E), Receipts.Valid s.U r :=
  ⟨_, pennies g⟩

private lemma wage (g : Slot (M := M) s A m x (fun i => E i ⊗ₒ G i) c)
    (ped : RankOne M s.U G) :
    MassBound s m E := by
  refine ⟨c+1,?_⟩
  filter_upwards [ped, g.tends.eventually (ge_mem_nhds (lt_add_one c))] with i eq hi
  simpa only [Bench.rank_tensor,eq,mul_one] using hi

lemma takes_stride [Serre.Available.{0}] [SingleLaw] (full : ∀ i, (p i).Full)
    (take : Takes P Q f s A B m)
    (ped : RankOne M s.U G)
    (g : Slot (M := M) s A m x (fun i => E i ⊗ₒ G i) c)
    (h : Slot (M := M) s B m y (fun i => E i ⊗ₒ G i) c)
    (cat : ∀ᶠ i in s.U.f, CatWords (A i) (Y i) (B i))
    (t : Trusted s P (ticket A E G)) (u : Trusted s Q (ticket B E G)) :
    (strideEdge f A B E).Sends s P Q := by
  have fee : PIT.Small s p m (fun i =>
      seamSigned P Q (Op.ofStep f) i (A i) (B i)
        (Slip.penny _ _ (A i)) (Slip.penny _ _ (B i))) := by
    simp only [seamSigned,spin,Plate.signedWr,penny]
    exact take
  refine sends_trust t u (pennies g) (pennies h) ?_
  apply SingleLaw.singleEdge full (wage g ped) fee
  exact cat.mono fun i z => ⟨(),(),fun _ => rfl,fun _ => rfl,rfl,rfl,plays_edge f E i z⟩
