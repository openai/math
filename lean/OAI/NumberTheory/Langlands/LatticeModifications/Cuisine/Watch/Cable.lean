module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Watch
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Run

import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Watch.Turn
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

/-!
# Placement through a watch

The cube placed at the watched context, or read by watching the cube placed
at the context. They differ by associators and possibly a braid.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Watch
open PIT Supply Cube

variable {I : Type} {M : Machine I} {n : ℕ}

/-- Readout box of a placed flight. -/
@[instance_reducible]
def view (a : Watch M) (φ : Flight M n) (v : Viewer M) (p : Batch M.N) :
    Box M n where
  obj z := a.box (p.mul (φ.load z))
  edge _ _ e := a.tape (((φ.path e.le).wl p).tape v.mask)

private theorem cable_pair (p q : Batch M.N) :
    ∃ f : ∀ z, MX M ((p.mul q).mul z) ((p.mul z).mul q),
    ∃ g : ∀ z, MX M ((p.mul z).mul q) ((p.mul q).mul z),
      (∀ z, (f z).seq (g z) = MX.id _ _) ∧
      (∀ z, (g z).seq (f z) = MX.id _ _) ∧
      (∀ z t (h : MX M z t), (f z).seq ((h.wl p).wr q) = (h.wl (p.mul q)).seq (f t)) := by
  refine ⟨fun z => (Rib.assoc _ _ _).hom.seq (((Rib.braid q z).hom.wl p).seq (Rib.assoc _ _ _).inv),
    fun z => (Rib.assoc _ _ _).hom.seq (((Rib.braid q z).inv.wl p).seq (Rib.assoc _ _ _).inv), ?_, ?_, ?_⟩
  · intro z
    rw [MX.assoc, MX.assoc, Rib.inv_hom_seq, ← MX.assoc (MX.wl _ _),
      ← MX.wl_seq, Rib.hom_inv, MX.wl_id, MX.id_seq, Rib.hom_inv]
  · intro z
    rw [MX.assoc, MX.assoc, Rib.inv_hom_seq, ← MX.assoc (MX.wl _ _),
      ← MX.wl_seq, Rib.inv_hom, MX.wl_id, MX.id_seq, Rib.hom_inv]
  · intro z t h
    have u : (Rib.assoc p z q).inv.seq ((h.wl p).wr q) =
        ((h.wr q).wl p).seq (Rib.assoc _ _ _).inv := by
      rw [← (Rib.assoc p z q).inv_hom_seq ((h.wr q).wl p), Rib.assoc_mid,
        MX.assoc, MX.assoc, Rib.hom_inv, MX.seq_id]
    rw [MX.assoc, MX.assoc, u, ← MX.assoc (MX.wl _ _), ← MX.wl_seq,
      Rib.braid_right, MX.wl_seq, MX.assoc, ← MX.assoc, Rib.assoc_right, MX.assoc]


private theorem cable (a : Watch M) (p : Batch M.N) :
    ∃ f : ∀ z, MX M ((a.box p).mul z) (a.box (p.mul z)),
    ∃ g : ∀ z, MX M (a.box (p.mul z)) ((a.box p).mul z),
      (∀ z, (f z).seq (g z) = MX.id _ _) ∧
      (∀ z, (g z).seq (f z) = MX.id _ _) ∧
      (∀ z t (h : MX M z t), (f z).seq (a.mx (h.wl p)) = (h.wl (a.box p)).seq (f t)) := by
  rcases a with _ | ⟨_|_,_,q⟩
  · dsimp [box,mx]
    exact ⟨fun _ => MX.id _ _,fun _ => MX.id _ _,fun _ => MX.id_seq _,fun _ => MX.id_seq _,
      fun _ _ _ => by rw [MX.id_seq,MX.seq_id]⟩
  · exact ⟨fun z => (Rib.assoc q p z).hom,fun z => (Rib.assoc q p z).inv,
      fun _ => Rib.hom_inv _,fun _ => Rib.inv_hom _,fun _ _ => Rib.assoc_right _ _⟩
  · exact cable_pair ..

lemma compare (a : Watch M) (φ : Flight M n) (v : Viewer M) (p : Batch M.N) (i : I) :
    (φ.box v (a.box p)).compare (a.view φ v p) i := by
  obtain ⟨f,g,l,r,u⟩ := cable a p
  let π {b c} (x : MX M b c) := x.val i (v.mask i)
  refine ⟨fun _ => π (f _),fun _ => π (g _),fun _ => congrArg π (l _),fun _ => congrArg π (r _),
    fun s t e => ?_⟩
  dsimp only [view]
  rw [← mx_tape]
  exact congrArg π (u ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Watch
