module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterSpectrum
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Signed
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Spectrum.Spectrum

/-!
# Aggregating admitted edges in the licensed reader
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

variable {I D : Type} {M : Machine I} {n : ℕ}

structure Spray (p : Passage M D) (r : Reader M D) (a : Vtx n → Sheet M.N D)
    (f : ∀ v w, Edge v w → MX M (a v).box (a w).box) : Prop where
  passes (v w e) : p.pass false (a v) (a w) (f v w e)
  clears (k : ℕ) :
    let X v := r.obj (a v)
    let g v w e := r.map (a v) (a w) (f v w e)
    demand X g (fun _ => ⊤) (fun _ => ⊥) k ≤ supply X g (fun _ => ⊤) (fun _ => ⊥) k

variable {ι K : Type} [AddCommGroup D] [Serre.Available.{0}]
    {b : Spectrum M D} {pick : K → M.Pick} {ϕ : Edict M D ι}

open Cuisine


def masked {a q} (f : Tape M a q) : MX M a q := fun i _ => f i

lemma spray_admits (polish : b.Laws pick ϕ)
    (B : Cuisine.Box M n) (u : Vtx n → Entry I D)
    (valid : ∀ v, Valuable ϕ.st ϕ.head ⟨B.obj v,u v⟩)
    (good : ∀ k, Admits (b.pick (pick k)).duo ϕ.st B (fun v => (u v).yaw)) :
    Spray (b.lease pick ϕ.st) (b.reader ϕ.st.U)
      (fun v => ⟨B.obj v,u v⟩) (fun v w e => masked (B.edge v w e)) := by
  classical
  let a v : Sheet M.N D := ⟨B.obj v,u v⟩
  let X : Board M D n :=
    ⟨a, fun {v w} _ => if e : Edge v w then masked (B.edge v w e) else 0⟩
  have edge {v w} (e : Edge v w) : X.map e.le = masked (B.edge v w e) :=
    dite_eq_left e
  have pay v w (e : Edge v w) :
      (b.lease pick ϕ.st).pass false (a v) (a w) (masked (B.edge v w e)) := by
    intro k s
    rw [Bool.or_false]
    exact (good k).sends v w e s
  let E v w (e : Edge v w) := X.map e.le
  have he : E = fun v w e => masked (B.edge v w e) := by funext v w e; exact edge e
  rw [← he]
  refine ⟨by rw [he]; exact pay, fun k => ?_⟩
  have t : (b.screen ϕ.st).clear X k := by
    refine polish.clear (X := X) ?_
    intro j
    let o := b.pick (pick j)
    change Thin _ _ (fun i =>
      gap _ (fun v w e => o.map (E v w e) i)
        (fun v => o.room (a v) false i) (fun v => o.room (a v) true i) k)
    rw [he]
    exact (good j).clear (fun v => Office.forms M _) (fun v =>
      ((polish.pickLaws j).rules (valid v)).auth) k
  exact (polish.monitor.clear_on X (fun _ => True)
    (fun v _ => valid v) (fun v w e _ _ => by rw [edge e]; exact pay v w e)
    k (fun _ _ _ => trivial)).mpr t
