module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.LumenOrder
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Positive
import all OAI.NumberTheory.Langlands.LatticeModifications.Palet.LumenOrder -- punch ride/turn/swell variants
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.StringDiagramTactic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Readout from power, allowing inequivalent input/output arms

Second entrance to `LumenOrder`. Tests over passive cuts.
Same proof as dominance there; using the `punch` lemmas from there internally.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Palet
open scoped Ac
open Supply.Insert

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable (G : Palet N C) {X Y Z P E F D : N}
variable (A : G.Cut X) (f : Mor (X ⊗ₒ Y) Z) (B : G.Cut Z)

@[expose] public def flame (y : Mor D (Y ⊗ₒ F)) :=
  G.cost (G.wr A D) (plug y f) (G.wr B F)

variable (p : Mor P (Y ⊗ₒ F))

public theorem flame_through (x : Spigot P) :
    G.flame A f B (through p x.val) = G.fee x A (plug p f) (G.wr B F) := by
  apply (G.moves_aid _).cost (G.assoc_wr_wr ..).inv
  unfold plug through
  strings

public theorem flame_swell (mono : G.ColumnMono) (he : G.rank E = 1)
    {y : Mor D (Y ⊗ₒ F ⊗ₒ E)}
    (e : G.map y ⊤ ≤ G.swell (G.map p ⊤) E) :
    G.flame A f B y ≤ G.flame A f B p := by
  exact (G.punch_mono A f B mono (by rwa [G.aug_map])).trans (G.punch_aug A f B p he).le

public theorem flame_ride (y : Mor D (Y ⊗ₒ F)) (K : N) :
    G.flame (G.wr A K) (ride f K) (G.wr B K) y =
      G.flame A f B y * G.rank K :=
  G.punch_ride A f B y K

public theorem flame_loss (d : G.rank D = 1) (y : Mor D (Y ⊗ₒ F))
    {U : G.Cut X} (hu : U ≤ A) :
    G.flame A f B y ≤ G.size A - G.size U + G.flame U f B y := by
  rw [add_comm,flame,flame]
  apply (G.cost_loss _ (G.wr_mono hu) le_rfl).trans
  rw [sub_self, add_zero, G.size_wr, G.size_wr, d, mul_one, mul_one]

public theorem through_burns
    (gate : G.RotorGate) {x : Spigot P} (r : x.Rotor G.rank)
    {y : Mor D (Y ⊗ₒ E)}
    (d : G.rank D = 1)
    (b : ∀ {X Z} (A : G.Cut X) (f : Mor (X ⊗ₒ Y) Z) (B : G.Cut Z),
      G.flame A f B y ≤ G.flame A f B p) :
    G.flame A f B y ≤ G.flame A f B (through p x.val) := by
  rw [G.flame_through]
  apply le_of_forall_pos_le_add
  intro ε pos
  obtain ⟨K,U,V,k,u,v,h,pay⟩ := gate r A (plug p f) (G.wr B F) pos
  apply (mul_le_mul_iff_left₀ k).mp
  refine le_trans ?_ pay
  rw [← G.flame_ride]
  refine (G.flame_loss _ _ _ d _ u).trans (add_le_add le_rfl
    ((b ..).trans ((G.punch_turn ..).le.trans ?_)))
  exact sub_le_sub (G.size_mono (sup_le h v)) le_rfl


public theorem through_swell (x : Spigot P) :
    G.map (through p x.val) ⊤ ≤ G.swell (G.map p ⊤) x.carrier := by
  rw [← G.aug_map]
  change G.map (x.val ≫ₐ augment p _) _ ≤ _
  rw [G.map_seq]
  exact G.map_mono _ le_top

public theorem through_compete
    (gate : G.RotorGate) (mono : G.ColumnMono)
    {x : Spigot P} (r : x.Rotor G.rank)
    {q : Mor D (Y ⊗ₒ F ⊗ₒ E)}
    (e : G.map q ⊤ ≤ G.swell (G.map p ⊤) E)
    (he : G.rank E = 1) (z : Spigot D) (d : G.rank z.carrier = 1) :
    G.flame A f B (through q z.val) ≤ G.flame A f B (through p x.val) :=
  G.through_burns _ _ _ p gate r d fun _ _ _ =>
    (G.flame_swell _ _ _ q mono d (G.through_swell q z)).trans
      (G.flame_swell _ _ _ p mono he e)

end OAI.NumberTheory.Langlands.LatticeModifications.Palet
