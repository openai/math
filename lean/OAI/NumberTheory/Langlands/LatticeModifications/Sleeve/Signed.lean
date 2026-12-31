module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Plays
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Slot
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Slot.Weight
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# From word fees to claims on sticker cubes
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Cuisine Payroll
variable {I : Type} {M : Machine I} {P : Battery M} {s : PIT.Station I}
    {p : Lamps M} {m : I → Marker} {x : Qty} {E : Battery M} {c : ℝ}

variable {A : I → Tokens}

private lemma stake (g : Slot (M := M) s A m x (fun i => E i ⊗ₒ P i) c)
    (ped : RankOne M s.U P) :
    MassBound s m E := by
  refine ⟨c+1,?_⟩
  filter_upwards [ped, g.tends.eventually (ge_mem_nhds (lt_add_one c))] with i eq hi
  simpa only [Bench.rank_tensor,eq,mul_one] using hi

private lemma peg (g : Slot s A m x E c) : Peg s A m :=
  g.lit.marked.mono fun _ h => h.1

private lemma auth {r : Receipts M (ticket A E P)} (h : Receipts.Valid s.U r) :
    Auth s A (fun i => r i ()) := by
  refine h.mono fun i hi => ?_
  simpa only [ticket,Batch.word_term] using hi ()

variable [SingleLaw]

lemma slot_sends {Y : I → Tokens} {f : StepOp Y P} {R S : Plate p}
    (fee : SignedPay s s.Open x R S (Op.ofStep f))
    {B y}
    (g : Slot (M := M) s A m x (fun i => E i ⊗ₒ P i) c)
    (h : Slot (M := M) s B m y (fun i => E i ⊗ₒ P i) c)
    (cat : ∀ᶠ i in s.U.f, CatWords (A i) (Y i) (B i))
    (ped : RankOne M s.U P)
    (full : ∀ i, (p i).Full) :
    (strideEdge f A B E).Sends s R S := by

  intro r t vr vt
  apply SingleLaw.singleEdge full (stake g ped)
    (tiny_seam fee g.lit.toMark g.stationOpen (peg h) (auth vr) (auth vt)
      (cat.mono fun _ h => h.add))
  exact cat.mono fun i c => ⟨(),(),fun _ => rfl,fun _ => rfl,rfl,rfl,plays_edge f E i c⟩

variable {n : ℕ}

lemma slot_clear {Y : Fin n → I → Tokens} {f : ∀ j, StepOp (Y j) P} {R S : Vtx n → Plate p}
    {A : Vtx n → I → Tokens} {y : Vtx n → Qty}
    (fee : SignedKS s s.Open (y ⊥) R S (fun j => Op.ofStep (f j)))
    (g : ∀ v, Slot (M := M) s (A v) m (y v) (fun i => E i ⊗ₒ P i) c)
    (cat : ∀ᶠ i in s.U.f, Paves (fun j => Y j i) (fun v => A v i))
    (ped : RankOne M s.U P)
    (full : ∀ i, (p i).Full)
    (r : ∀ v, Receipts M (ticket (A v) E P)) (valid : ∀ v, Receipts.Valid s.U (r v))
    (k : ℕ) :
    Thin s p (boxFee (strideBox f A E).edge R S r k) := by
  apply SingleLaw.singleCube full (stake (g ⊥) ped)
    (tiny_tooth (fun _ => True) (peg (g ⊥)) (peg (g ⊤)) (fun v _ => auth (valid v))
      (cat.mono fun _ h a b e => (h a b e).add) k
      (fun fit z => fee _ _ (g _).lit.toMark (g _).stationOpen fit _ (fun a => z a trivial) k))
  exact cat.mono fun i c => ⟨fun _ => (),fun _ _ => rfl,fun _ => rfl,plays_box f E i c⟩


section climb

variable {D ι : Type} [AddCommGroup D] (d : Duplex p D)
  {Y : Fin n → I → Tokens} {f : ∀ j, StepOp (Y j) P}

structure Admits (s : PIT.Station I) (B : Cuisine.Box M n) (u : Vtx n → D) : Prop where
  sends (v w e b) : (B.edge v w e).Sends s (d.cut (u v) b) (d.cut (u w) b)
  clear (r : ∀ v, Receipts M (B.obj v)) (valid : ∀ v, Receipts.Valid s.U (r v)) (k) :
    Thin s p (boxFee B.edge (fun v => d.hi (u v)) (fun v => d.lo (u v)) r k)

omit [SingleLaw] in
private lemma arithmetic (u : Vtx n → D) (b : D)
    (step : ∀ v w, Edge v w → u w = u v + b) (v) :
    u v = u ⊥ + level v • b :=
  chain (P := fun v => u v = u ⊥ + level v • b)
    (by simp [level, show (⊥ : Vtx n) = fun _ => false from rfl])
    (fun e h => by rw [step _ _ e,h,e.level,add_smul,one_smul,add_assoc])

lemma admits_slot {h : Heading D ι} {w b} {y : Vtx n → Qty} {u : Vtx n → D}
    (fee : RunsFee s s.Open d h w b (fun j => Op.ofStep (f j)))
    (full : ∀ i, (p i).Full)
    (live : ∀ v, h.live (y v) (u v)) (zone : ∀ v, d.zone (y v) (u v))
    (hop : ∀ v t, Edge v t → y t = y v + w ∧ u t = u v + b)
    {A : Vtx n → I → Tokens}
    (g : ∀ v, Slot (M := M) s (A v) m (y v) (fun i => E i ⊗ₒ P i) c)
    (cat : ∀ᶠ i in s.U.f, Paves (fun j => Y j i) (fun v => A v i))
    (ped : RankOne M s.U P) :
    Admits d s (strideBox f A E) u where
  sends v t e c := by
    rw [(hop v t e).2]
    exact slot_sends (fee.pay (zone v) e.step.choose c) (g v) (g t)
      (cat.mono fun _ h => h v t e) ped full
  clear r valid k := by
    refine slot_clear ?_ g cat ped full r valid k
    have ay := arithmetic y w (fun v t e => (hop v t e).1)
    have au := arithmetic u b (fun v t e => (hop v t e).2)
    have ks := fee.cube (y ⊥) (u ⊥) (fun v => by rw [← ay,← au]; exact live v)
    simpa only [← au] using ks
