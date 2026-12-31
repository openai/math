module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Respool
public import OAI.NumberTheory.Langlands.LatticeModifications.RibOps
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.Reroute
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.Streams
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.LatticeModifications.Shank
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

/-!
# Neutrality and passive ribbon swaps on spectator wire
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

namespace PktPerm

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
variable {R : Graded N G} {F : AF N C} {A : Active F}
variable {p q a b : Pkt N G}

lemma commute_wl (d : PktPerm p q) (f : Mat R A a b) :
    ((d.wl a).hom R A).seq (f.wr q) = (f.wr p).seq ((d.wl b).hom R A) := by
  apply natural
  rintro ⟨i,j⟩ ⟨k,l⟩
  change Ent.seq _ ((f.wr _).at (i,d.reindex j) (k,d.reindex l)) = _
  by_cases e : j = l
  · subst l
    rw [Mat.wr_same, Mat.wr_same]
    refine Ent.square (like_forth ..) (like_forth ..) ((Car.Like.refl _).wr _)
      ((Car.Like.refl _).wr _) ?_
    simp only [wl, Car.whiskR, Car.whiskL, Car.arr_mk, IsoA.tensor, IsoA.refl]
    simp only [Pkt.mul, Atom.mul, Equiv.prodCongr, Prod.map, Equiv.refl,
      Equiv.coe_fn_mk, id_eq]
    streams A [-((d.iso j).hom)] <;> strings
  · erw [Mat.wr_ne _ _ _ _ (d.reindex.injective.ne e), Mat.wr_ne _ _ _ _ e,
      Ent.zero_seq, Ent.seq_zero]
    rfl

end PktPerm

namespace PIT.Tape

open Filter

variable {I : Type} {M : Machine I} (s : Station I) (p : Lamps M) {a b : Batch M.N}
variable (h : ∀ i, (p i).Good) (f : Tape M a b)
include h

lemma neutral_wr_perm {c d : Batch M.N}
    (perm : ∀ᶠ i in s.U.f, Nonempty (PktPerm (c i) (d i))) :
    (f.wr c).Neutral s p ↔ (f.wr d).Neutral s p := by
  rw [neutral_damage, neutral_damage]
  apply tendsto_congr'
  filter_upwards [perm] with i ⟨r⟩
  change (p i).damage (M.fire i ((f.val i).wr _)) = _
  rw [← (h i).damage_seq_iso _ (Machine.fire_iso (r.wl (b i))), ← Machine.fire_seq,
    ← r.commute_wl, Machine.fire_seq, (h i).damage_iso_seq (Machine.fire_iso _)]
  rfl

lemma neutral_roll (c d : Batch M.N) :
    ((f.wl c).wr d).Neutral s p ↔ ((f.wr c).wr d).Neutral s p :=
  calc
    _ ↔ ((f.wr d).wl c).Neutral s p :=
      neutral_perm s p h (fun _ => .assoc ..) (fun _ => .assoc ..) fun _ => PktPerm.assoc_mid ..
    _ ↔ ((f.wr d).wr c).Neutral s p :=
      (neutral_perm s p h (fun _ => .braid ..) (fun _ => .braid ..)
        fun _ => PktPerm.braid_left ..).symm
    _ ↔ _ := by
      rw [neutral_assoc s p h, neutral_assoc s p h]
      exact neutral_wr_perm s p h f (.of_forall fun _ => ⟨.braid ..⟩)

end PIT.Tape
end OAI.NumberTheory.Langlands.LatticeModifications
