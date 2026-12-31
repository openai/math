module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lumen
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.RotorGate
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.StringDiagramTactic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Dominance after reading

Suppose the Palet passes the Hall criterion for rotors (`RotorGate`),
and rectangles of an arbitrary cut against a passive column are monotone
in the passive image (`ColumnMono`). Then a rated spigot -- one read from
a rotor via a column covering the cut -- beats any spigot diving under
that cut.

Indeed, to compare against a diving fee, the **column** cost of the read
test dominates that fee because of column monotonicity, and the **read**
fee is the rotor fee testing this column. Use the rotor Hall criterion:
it gives a split obstruction to through-flow, shrinking the input and
growing the output so column cost passes to zero. The growth/decay here
bounds the diving fee as well: at input we do the shrinking on the diving
side so the loss is unscaled, then switch to the column cost before
growing the output.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palet

open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable (G : Palet N C) {X Y Z P E F : N}

@[expose] public def ColumnMono : Prop :=
  ∀ {X P Q Y : N} {p : Mor P Y} {q : Mor Q Y},
    G.map p ⊤ ≤ G.map q ⊤ →
    ∀ A : G.Cut X, G.map (X ◁ₐ p) (G.wr A P) ≤ G.map (X ◁ₐ q) (G.wr A Q)

variable {Q D : N}
variable (A : G.Cut X) (f : Mor (X ⊗ₒ Y) Z) (B : G.Cut Z)

private def punch (p : Mor P (Y ⊗ₒ F)) : ℝ :=
  G.cost (G.wr A P) (plug p f) (G.wr B F)

theorem punch_mono (h : G.ColumnMono) {p : Mor P (Y ⊗ₒ F)} {q : Mor Q (Y ⊗ₒ F)}
    (e : G.map p ⊤ ≤ G.map q ⊤) :
    G.punch A f B p ≤ G.punch A f B q := by
  rw [punch, plug, G.cost_seq, punch, plug, G.cost_seq _ (_ ◁ₐ q)]
  exact G.cost_mono _ (h e A) le_rfl

variable (p : Mor P (Y ⊗ₒ F))

theorem punch_iso {i : Mor F E} (e : i.IsIso) :
    G.punch A f B (p ≫ₐ Y ◁ₐ i) = G.punch A f B p := by
  symm
  apply (G.moves_aid _).cost (G.wl_wr B e)
  unfold plug
  strings

def augment (D : N) : Mor (P ⊗ₒ D) (Y ⊗ₒ (F ⊗ₒ D)) :=
  p ▷ₐ D ≫ₐ (tAssoc ..).hom

theorem aug_map (D : N) : G.map (augment p D) ⊤ = G.swell (G.map p ⊤) D := by
  rw [augment, G.map_seq, swell, ← G.map_wr,G.wr_top]

theorem punch_aug (hd : G.rank D = 1) :
    G.punch A f B (augment p D) = G.punch A f B p := by
  symm
  rw [← mul_one (G.punch A f B p), ← hd, punch, ← G.cost_wr]
  apply (G.assoc_wr_wr ..).cost (G.assoc_wr_wr ..)
  unfold plug augment
  strings

def turn (F E D : N) : Mor ((F ⊗ₒ E) ⊗ₒ D) ((F ⊗ₒ D) ⊗ₒ E) :=
  (tAssoc ..).hom ≫ₐ F ◁ₐ (tBraid ..).hom ≫ₐ (tAssoc ..).inv

theorem moves_turn (E D : N) :
    G.Moves (G.wr (G.wr A E) D) (turn X E D) (G.wr (G.wr A D) E) :=
  (G.assoc_wr_wr ..).seq ((G.wl_wr A (tBraid ..).hom_isIso).seq (G.assoc_wr_wr ..).inv)

theorem swell_turn (S : G.Cut (Y ⊗ₒ F)) (E D : N) :
    G.map (Y ◁ₐ turn F E D) (G.swell (G.swell S E) D) = G.swell (G.swell S D) E := by
  have t := (G.moves_turn S E D).eq
  unfold swell
  rw [← G.map_wr, ← G.map_wr, ← t]
  simp only [← G.map_seq]
  congr 1
  unfold turn
  strings

variable {y : Spigot Y} {S : G.Cut (Y ⊗ₒ F)}

theorem dives_punch (hy : G.Dives F S y) :
    ∃ (D : N) (q : Mor y.carrier (Y ⊗ₒ (F ⊗ₒ D))),
      G.rank D = 1 ∧ G.map q ⊤ ≤ G.swell S D ∧ G.punch A f B q = G.fee y A f B := by
  obtain ⟨D,hd,i,hi⟩ := hy.witness
  refine ⟨D,_,hd,?_,G.punch_iso A f B _ i.hom_isIso⟩
  have h := G.map_mono (tAssoc Y F D).hom hi
  rw [G.map_seq,G.map_seq,G.map_inv_hom] at h
  rw [G.map_seq]
  exact h

theorem dives_le (h : G.ColumnMono) (hy : G.Dives F S y) (hp : G.map p ⊤ = S) :
    G.fee y A f B ≤ G.punch A f B p := by
  obtain ⟨D,q,hd,hq,e⟩ := G.dives_punch A f B hy
  rw [← e, ← G.punch_aug A f B p hd]
  apply G.punch_mono A f B h
  rwa [G.aug_map,hp]

theorem dives_le_swell (h : G.ColumnMono) (hy : G.Dives F S y)
    (p : Mor P (Y ⊗ₒ (F ⊗ₒ E))) (he : G.rank E = 1) (hp : G.map p ⊤ = G.swell S E) :
    G.fee y A f B ≤ G.punch A f B p := by
  obtain ⟨D,q,hd,hq,e⟩ := G.dives_punch A f B hy
  have iso : (turn F E D).IsIso := (G.moves_turn ⊥ E D).iso
  rw [← e, ← G.punch_aug A f B p hd, ← G.punch_aug A f B q he,
    ← G.punch_iso A f B (augment p D) iso]
  apply G.punch_mono A f B h
  rw [G.map_seq,G.aug_map,G.aug_map,hp,G.swell_turn]
  exact G.map_mono _ (G.wr_mono hq)

theorem punch_turn (U : G.Cut (X ⊗ₒ E)) :
    G.punch U (ride f E) (G.wr B E) p =
      G.cost (G.wr U P) (ride (plug p f) E) (G.wr (G.wr B F) E) := by
  apply (G.moves_aid _).cost (G.moves_turn ..)
  unfold turn ride plug
  strings

theorem punch_ride (E : N) :
    G.punch (G.wr A E) (ride f E) (G.wr B E) p =
      G.punch A f B p * G.rank E := by
  rw [G.punch_turn, punch, ← G.cost_wr]
  apply (G.moves_turn ..).cost (G.moves_aid _)
  unfold turn ride plug
  strings

theorem fee_ride (y : Spigot Y) (E : N) :
    G.fee y (G.wr A E) (ride f E) (G.wr B E) = G.fee y A f B * G.rank E :=
  G.punch_ride A f B y.val E

theorem fee_loss (hy : G.rank y.carrier = 1) {U : G.Cut X} (hu : U ≤ A) :
    G.fee y A f B ≤ G.size A - G.size U + G.fee y U f B := by
  rw [add_comm,fee,fee]
  apply (G.cost_loss _ (G.wr_mono hu) le_rfl).trans
  rw [sub_self, add_zero, G.size_wr, G.size_wr, hy, mul_one, mul_one]

variable {x : Spigot Y}

-- As in `Star.star_of_rotor`.
theorem fee_reads (hx : G.Reads F p x) :
    ∃ w : Spigot P, w.Rotor G.rank ∧
      G.fee x A f B = G.fee w A (plug p f) (G.wr B F) := by
  obtain ⟨w, hw, D, hD, i, j, e⟩ := hx
  refine ⟨w, hw, ?_⟩
  have s := (G.wl_wr A i.hom_isIso).seq (G.assoc_wr_wr ..).inv
  have t := ((G.wl_wr B j.hom_isIso).seq (G.assoc_wr_wr ..).inv).seq
    (G.assoc_wr_wr ..).inv
  rw [← mul_one (G.fee w ..), ← hD]
  unfold fee
  rw [← G.cost_wr]
  apply s.cost t
  trans X ◁ₐ (x.val ≫ₐ Y ◁ₐ j.hom ≫ₐ (tAssoc ..).inv) ≫ₐ (tAssoc ..).inv ≫ₐ
    ((tAssoc X Y F).inv ≫ₐ f ▷ₐ F) ▷ₐ (w.carrier ⊗ₒ D) ≫ₐ (tAssoc ..).inv
  · unfold plug
    strings
  · rw [e]
    unfold plug
    strings

theorem fee_dominates (gate : G.RotorGate) (hx : G.Reads F p x)
    (hy : G.rank y.carrier = 1)
    (bound : ∀ {X Z} (A : G.Cut X) (f : Mor (X ⊗ₒ Y) Z) (B : G.Cut Z),
      G.fee y A f B ≤ G.punch A f B p) :
    G.fee y A f B ≤ G.fee x A f B := by
  obtain ⟨w,hw,e⟩ := G.fee_reads A f B p hx
  rw [e]
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨E,U,V,pos,hu,hv,block,pay⟩ := gate hw A (plug p f) (G.wr B F) he
  apply (mul_le_mul_iff_left₀ pos).mp
  refine le_trans ?_ pay
  rw [← G.fee_ride]
  refine (G.fee_loss _ _ _ hy hu).trans (add_le_add le_rfl ((bound ..).trans ?_))
  rw [G.punch_turn, cost]
  exact sub_le_sub (G.size_mono (sup_le block hv)) le_rfl

public theorem beats_of_rated (gate : G.RotorGate) (mono : G.ColumnMono)
    (hx : G.Rated F S x) (hy : G.Dives F S y) : G.Beats x y where
  rank := hx.dives.rank
  rank' := hy.rank
  le A f B := by
    rcases hx.2 with ⟨P,p,hp,hr⟩ | ⟨D,hd,P,p,hp,hr⟩
    · exact G.fee_dominates A f B p gate hr hy.rank fun _ _ _ =>
        G.dives_le _ _ _ p mono hy hp
    · exact G.fee_dominates A f B p gate hr hy.rank fun _ _ _ =>
        G.dives_le_swell _ _ _ mono hy p hd hp

end OAI.NumberTheory.Langlands.LatticeModifications.Palet
