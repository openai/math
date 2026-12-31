module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Pocket

/-!
# Playing pocket keys

Talk involving a player depends on a pocket action functor, with a
chosen identification on the unit ("idol"). Each key can be played
as a column or row, transporting to that idol at one end.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

variable {P C D E : Ac.{0}} {u : P}

structure Player (u : P) (C : Ac.{0}) where
  act : AF P C
  idol : C
  stop : IsoA (act u) idol

namespace Player
variable (x : Player u C)

def col {v : P} (f : Mor u v) : Mor x.idol (x.act v) :=
  x.stop.inv ≫ₐ x.act.map f

def row {v : P} (g : Mor v u) : Mor (x.act v) x.idol :=
  x.act.map g ≫ₐ x.stop.hom

def play (f : Mor u u) : Mor x.idol x.idol :=
  x.stop.inv ≫ₐ x.act.map f ≫ₐ x.stop.hom

lemma col_sum {v : P} {n : ℕ} (f : Fin n → Mor u v) :
    x.col (∑ j, f j) = ∑ j, x.col (f j) := by
  rw [col, AF.map_sum, Mor.seq_sum]
  rfl

lemma col_row {v : P} (f : Mor u v) (g : Mor v u) :
    x.col f ≫ₐ x.row g = x.play (f ≫ₐ g) := by
  simp only [col, row, play, Mor.seq_assoc, AF.map_seq]

lemma row_col {v : P} (g : Mor v u) (f : Mor u v) :
    x.row g ≫ₐ x.col f = x.act.map (g ≫ₐ f) := by
  rw [row, col, Mor.seq_assoc, IsoA.hom_inv_seq, AF.map_seq]

lemma play_col {v : P} (f : Mor u u) (g : Mor u v) :
    x.col (f ≫ₐ g) = x.play f ≫ₐ x.col g := by
  unfold play col
  rw [AF.map_seq, Mor.seq_assoc, Mor.seq_assoc, IsoA.hom_inv_seq]

lemma total {v : P} {n : ℕ} (f : Fin n → Mor v u) (g : Fin n → Mor u v)
    (h : ∑ j, (f j ≫ₐ g j) = aid v) :
    ∑ j, (x.row (f j) ≫ₐ x.col (g j)) = aid (x.act v) := by
  simp only [row_col, ← AF.map_sum, h, AF.map_aid]

def keys {v : P} (k : Keys u v) : Keys x.idol (x.act v) :=
  ⟨k.n, fun j => x.row (k.inMap j), fun j => x.col (k.outMap j), x.total _ _ k.total⟩

variable {x} {y : Player u D}

structure Feedback (x : Player u C) (y : Player u D) (t : AF C D) where
  run : AI y.act (x.act.seq t)
  naked : IsoA y.idol (t x.idol)
  unit : y.stop.hom ≫ₐ naked.hom = (run.app u).hom ≫ₐ t.map x.stop.hom

namespace Feedback

variable {t : AF C D} (p : x.Feedback y t)

lemma undo : p.naked.hom ≫ₐ t.map x.stop.inv = y.stop.inv ≫ₐ (p.run.app u).hom := by
  apply y.stop.hom_isIso.cancel_left.mp
  erw [← Mor.seq_assoc, p.unit, Mor.seq_assoc, ← t.map_seq,
    IsoA.hom_inv, AF.map_aid, Mor.seq_aid, IsoA.hom_inv_seq]

lemma col {v : P} (f : Mor u v) :
    p.naked.hom ≫ₐ t.map (x.col f) = y.col f ≫ₐ (p.run.app v).hom := by
  unfold Player.col
  rw [AF.map_seq, ← Mor.seq_assoc, p.undo, Mor.seq_assoc,
    Mor.seq_assoc, p.run.natural]
  rfl

lemma play (f : Mor u u) :
    p.naked.hom ≫ₐ t.map (x.play f) = y.play f ≫ₐ p.naked.hom := by
  unfold Player.play
  rw [AF.map_seq, ← Mor.seq_assoc, p.undo, Mor.seq_assoc,
    Mor.seq_assoc, Mor.seq_assoc, p.unit, ← Mor.seq_assoc (y.act.map f), p.run.natural,
    AF.map_seq, Mor.seq_assoc]
  rfl

end Feedback
end Player

/-- Matrix speaking through two presentations. -/
lemma matrix_pass {a b X Y : C} (n : ℕ)
    (r : Fin n → Mor X a) (c : Fin n → Mor a X)
    (s : Fin n → Mor Y b) (d : Fin n → Mor b Y)
    (t : ∑ j, (r j ≫ₐ c j) = aid X)
    (w : ∑ j, (s j ≫ₐ d j) = aid Y)
    (e : IsoA a b)
    (h : ∀ i j, (c i ≫ₐ r j) ≫ₐ e.hom = e.hom ≫ₐ d i ≫ₐ s j) :
    ∃ f : IsoA X Y, ∀ i, c i ≫ₐ f.hom = e.hom ≫ₐ d i := by
  have go {a b X Y : C}
      (r : Fin n → Mor X a) (c : Fin n → Mor a X)
      (s : Fin n → Mor Y b) (d : Fin n → Mor b Y)
      (w : ∑ j, (s j ≫ₐ d j) = aid Y)
      (e : IsoA a b)
      (h : ∀ i j, (c i ≫ₐ r j) ≫ₐ e.hom = e.hom ≫ₐ d i ≫ₐ s j) :
      ∃ f : Mor X Y, ∀ i, c i ≫ₐ f = e.hom ≫ₐ d i := by
    refine ⟨∑ j, (r j ≫ₐ e.hom ≫ₐ d j), fun i => ?_⟩
    rw [Mor.seq_sum]
    simp_rw [← Mor.seq_assoc (c i), ← Mor.seq_assoc _ e.hom, h]
    simp only [Mor.seq_assoc, ← Mor.seq_sum, w, Mor.seq_aid]
  obtain ⟨f,hf⟩ := go r c s d w e h
  obtain ⟨g,hg⟩ := go s d r c t e.symm (fun i j => by
    apply e.hom_isIso.cancel_left.mp
    erw [← Mor.seq_assoc, ← h i j, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid, IsoA.hom_inv_seq])
  change ∀ i, d i ≫ₐ g = e.inv ≫ₐ c i at hg
  refine ⟨⟨f,g,Keys.ext ⟨n,r,c,t⟩ ?_, Keys.ext ⟨n,s,d,w⟩ ?_⟩, hf⟩
  · intro i; change c i ≫ₐ _ = _
    rw [← Mor.seq_assoc, hf, Mor.seq_assoc, hg, IsoA.hom_inv_seq, Mor.seq_aid]
  · intro i; change d i ≫ₐ _ = _
    rw [← Mor.seq_assoc, hg, Mor.seq_assoc, hf, IsoA.inv_hom_seq, Mor.seq_aid]

namespace Pocket

variable {S E : Ac.{0}} [Tensor S] {F : AF S E} {A : Active F}
variable {T : Store.{0}} (d : Stored T A) (r : T.Region)

/-- Wiring player. -/
abbrev spool (X : S) : Player (unit d r) E :=
  ⟨left d r X, F X, F.iso (tRUnit X)⟩

lemma col_wr {X Y : S} (f : Mor (F X) (F Y))
    {v : Pocket d r} (g : Mor (unit d r) v)
    (h : A.Commute f ((forget d r).map g)) :
    (spool d r X).col g ≫ₐ A.wr f (wire d r v) = f ≫ₐ (spool d r Y).col g := by
  apply (F.iso (tRUnit X)).hom_isIso.cancel_left.mp
  unfold Player.col
  erw [Mor.seq_assoc, IsoA.hom_inv_seq, AF.iso_hom,
    ← Mor.seq_assoc _ f, ← A.wr_unit, Mor.seq_assoc (A.wr f _)]
  erw [(F.iso (tRUnit Y)).hom_inv_seq]
  exact h.eq.symm

lemma play_comm {X Y : S} (f : Mor (F X) (F Y)) (s : Mor (unit d r) (unit d r))
    (h : A.Commute f ((forget d r).map s)) :
    f ≫ₐ (spool d r Y).play s = (spool d r X).play s ≫ₐ f := by
  unfold Player.play
  erw [← Mor.seq_assoc _ _ (spool d r Y).stop.hom,
    ← Mor.seq_assoc _ _ (spool d r X).stop.hom,
    ← Mor.seq_assoc f]
  erw [← col_wr d r f s h, Mor.seq_assoc, A.wr_unit]
  erw [Mor.seq_assoc _ (spool d r X).stop.hom f]
  rfl

lemma play_nat {X Y : S} (f : Mor X Y) (s : Mor (unit d r) (unit d r)) :
    F.map f ≫ₐ (spool d r Y).play s = (spool d r X).play s ≫ₐ F.map f :=
  play_comm d r _ _ (Active.Commute.passive_left ..)

end Pocket

/-- Viewing player, with a comparison. -/
structure Eyeline {S E : Ac.{0}} [Tensor S] {F : AF S E} {A : Active F}
    {T : Store.{0}} {d : Stored T A} {r : T.Region}
    (x : Player (Pocket.unit d r) C) where
  view : AF C E
  wire : S
  fb : x.Feedback (Pocket.spool d r wire) view

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
