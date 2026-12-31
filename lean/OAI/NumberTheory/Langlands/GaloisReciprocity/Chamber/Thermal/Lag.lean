module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Thermal.Walk
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Coil
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Bath walk

The profile lag on a reel walks along the prefix partitions. The
profile plus one tick on a repeated port walks along the refinements
where at each pitch we also read that port on the next chip. The
repeated-port equilibration can thus be followed one step at a time;
we need no assumption of global associativity.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

variable {A B C : Alphabet} {S : Static} (T : Thermal S) {m n : ℕ}

namespace Thermal

variable {T}

lemma walk_pack {f : Fin n → S.Flag A} {r : Fin n → Fin m → A → A → Prop}
    (h : ∀ i, T.Walk (f i) (r i)) :
    T.Walk (Coil.pack f) (fun j x y => ∀ i, r i j (x i) (y i)) := by
  induction n with
  | zero =>
    rw [Coil.pack_nil]
    exact (T.walk_zero ..).congr (fun _ _ _ => ⟨fun _ i => i.elim0, fun _ => trivial⟩)
  | succ n ih =>
    rw [Coil.pack_succ]
    exact (((h 0).adjoin (ih (fun i => h i.succ))).run _).congr
      (fun _ _ _ => by symm; exact Fin.forall_fin_succ)

/-- Contrib of one chip to the walk. Read detail at its own stage, full
chip thereafter. -/
lemma Reads.walk_chip {X : S.Flag A} {r} (h : T.Reads X r) (i : Fin n) :
    T.Walk (T.heat A (Reel.temp i) + X)
      (fun j x y => (i < j → x = y) ∧ (i = j → r x y)) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Reel.temp_zero]
      refine walk_succ.mpr ⟨_, _, add_comm _ _, h.congr (by simp), ?_⟩
      exact (T.walk_heat A n).congr (by simp [Ne.symm (Fin.succ_ne_zero _)])
    · rw [Reel.temp_succ]
      refine walk_succ.mpr ⟨_, _, (zero_add _).symm,
        (T.reads_zero A).congr (by simp), (ih i).congr (by simp)⟩

lemma Reads.walk_reel (e : Reel A n) {X : S.Flag e.Chip} {r} (h : T.Reads X r) :
    T.Walk (T.lag e + e.pack (fun _ => X))
      (fun j x y => e.Agree j x y ∧ r (e.enc x j) (e.enc y j)) := by
  rw [lag, Reel.pack_add]
  refine ((walk_pack (fun i => h.walk_chip i)).run e.enc.symm.port).congr ?_
  intro j x y
  exact ⟨fun p => ⟨fun i => (p i).1, (p j).2 rfl⟩,
    fun p i => ⟨p.1 i, by rintro rfl; exact p.2⟩⟩

variable (T)

lemma walk_lag (e : Reel A n) : T.Walk (T.lag e) e.Agree := by
  have h := (T.reads_zero _).walk_reel e
  rw [Reel.pack, Coil.pack_zero, Rack.run_zero, add_zero] at h
  exact h.congr (fun _ _ _ => by simp)

lemma walk_lag_spool (e : Reel A n) (p : Port B e.Chip) :
    T.Walk (T.lag e + T.tag (e.spool p) 1)
      (fun j x y => e.Agree j x y ∧ p.get (e.enc x j) = p.get (e.enc y j)) := by
  rw [Reel.tag_spool]
  exact (T.reads_tag p).walk_reel e

lemma gate_lag (e : Reel A n) (f : Reel B n) (g : A.Gate B)
    (h : ∀ j x y, e.Agree j (g.symm x) (g.symm y) ↔ f.Agree j x y) :
    S.run g.port (T.lag e) = T.lag f :=
  ((T.walk_lag e).run _).eq_of (T.walk_lag f) h

lemma ctrl_lag (e : Reel A n) (p q : Port A B) (h : p.get = q.get) :
    S.run p (T.lag e) = S.run q (T.lag e) :=
  (T.walk_lag e).run_congr p q (fun _ _ _ => by rw [h])

lemma prod_lag (e : Reel A n) (f : Reel B n) (k : Reel C n) (g : (A.prod B).Gate C)
    (h : ∀ j x y,
      k.Agree j x y ↔ e.Agree j (g.symm x).1 (g.symm y).1 ∧ f.Agree j (g.symm x).2 (g.symm y).2) :
    S.run g.port (S.screen.adjoin (T.lag e) (T.lag f)) = T.lag k :=
  (((T.walk_lag e).adjoin (T.walk_lag f)).run g.port).eq_of
    (T.walk_lag k) (fun j x y => (h j x y).symm)

lemma hit_lag (e : Reel B n) (g : (A.prod B).Gate (A.prod B))
    (h : ∀ j x y,
      ((g.symm x).1 = (g.symm y).1 ∧ e.Agree j (g.symm x).2 (g.symm y).2)
        ↔ x.1 = y.1 ∧ e.Agree j x.2 y.2) :
    S.run g.port (S.screen.adjoin (T.heat A n) (T.lag e)) =
      S.screen.adjoin (T.heat A n) (T.lag e) :=
  let w := (T.walk_heat A n).adjoin (T.walk_lag e)
  (w.run g.port).eq_of w h

end Thermal

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
