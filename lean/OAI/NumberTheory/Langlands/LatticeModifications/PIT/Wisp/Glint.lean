module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shank
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneGrain
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value
public import OAI.NumberTheory.Langlands.TensorScalar
import OAI.NumberTheory.Langlands.LatticeModifications.Mat.Shank
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Inlet

/-!
# Threading a scalar along a grove
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac
open Filter

variable {I : Type} {M : Machine I}
def Wisp (M : Machine I) := ∀ i, Mor (tUnit (M.N i)) (tUnit (M.N i))

namespace Wisp

variable (w : Wisp M) {i : I}

def arr (i : I) (x : M.N i) := (M.bench i).F.map (tScalar (w i) x)

lemma wl (X Y : M.N i) :
    (M.bench i).A.wl X (w.arr i Y) = w.arr i (X ⊗ₒ Y) := by
  rw [arr, arr, Active.wl_passive, ← tScalar_tensor_right]

lemma wr (X Y : M.N i) :
    (M.bench i).A.wr (w.arr i X) Y = w.arr i (X ⊗ₒ Y) := by
  rw [arr, arr, Active.wr_passive, ← tScalar_tensor_left]

def shoot (x : Grain M.N) : Shoot M x x :=
  Shoot.fromWire M x x rfl fun i => w.arr i _

theorem legal {H : Hedge M} (h : H.guard = .any M) (x) : H.Legal (w.shoot x) where
  width := .of_forall fun _ => le_rfl
  supports := .of_forall fun i =>
    Shuttle.supports_ofEq (x := x.atom i) (y := x.atom i) (M.bench i).s _ rfl
      ((M.bench i).s.supports_passive (H.region i) (tScalar (w i) _))
  accepts := by rw [h]; exact .of_forall fun _ => trivial

def Gleam {p : Batch M.N} (f : MX M p p) : Prop :=
  ∀ i j, (f i j).Shank fun _ => w.arr i _

lemma gleam (x) : w.Gleam (w.shoot x).mx := by
  intro i j
  refine ⟨fun _ => rfl, fun _ _ n => (n rfl).elim⟩

theorem spell {D} [AddCommGroup D] {G : Grove M} (h : G.hedge.guard = .any M)
    (eff : D → Prop) (x : (G.seeds eff).Obj) :
    ∃ e : (G.seeds eff).edge x x, w.Gleam (G.mx eff e) := by
  obtain ⟨x,u⟩ := x
  let k : G.edge x x := ⟨_, w.legal h _⟩
  exact ⟨.horizontal (G := G.graph) (x := x) (y := x) k u, w.gleam _⟩

variable {w} {p : Batch M.N} {f : MX M p p}

theorem Gleam.wl (h : w.Gleam f) (q : Batch M.N) : w.Gleam (f.wl q) := by
  intro i j
  simpa only [Wisp.wl] using! (h i j).wl (q i)

theorem Gleam.wr (h : w.Gleam f) (q : Batch M.N) : w.Gleam (f.wr q) := by
  intro i j
  simpa only [Wisp.wr] using! (h i j).wr (q i)

theorem Gleam.fire (h : w.Gleam f) (i j) : M.fire i (f i j) = w.arr i _ := by
  have t : ∑ k, (M.bench i).F.map (M.off i (p i) k) ≫ₐ (M.bench i).F.map (M.into i (p i) k)
      = aid _ := by
    simpa using congrArg (M.bench i).F.map (M.wire_total i (p i))
  rw [← Mor.aid_seq (M.fire i _), ← Mor.aid_seq (w.arr i _),
    ← t, Mor.sum_seq, Mor.sum_seq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Mor.seq_assoc, Mor.seq_assoc, (h i j).into, Wisp.wr, arr, arr, ← AF.map_seq, tScalar_nat, AF.map_seq]

end Wisp

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
