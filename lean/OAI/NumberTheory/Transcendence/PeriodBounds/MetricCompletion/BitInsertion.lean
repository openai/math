module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.GateRepetition
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic

/-!
# Replica bit insertion (`emit` or refolding)

At the insertion stage emit is simply the doubling gate itself, applied
to an arbitrary two-copy state at the same stage. Thereafter repeat
as for any gate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Reel

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology

variable {R : Type 1} [GateSystem R] [Coherent R]
variable {X : R → Type 1} [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [Nice X] [∀ A, Nonempty (X A)]
variable {A B : Reel R}
variable {m n : ℕ}

/-- Refolding after the first m bits counted from absolute zero. -/
def emit (a : A.birth ≤ m) : Rep X (A ◇ A) ≃ Rep X A :=
  tour (max_le a a) (ahead a 1) (A.next a)

lemma emit_apply (a : A.birth ≤ m) :
    ⇑(emit (X := X) a) = perform (A := A ◇ A) (max_le a a) (ahead a 1) (A.next a) := rfl

lemma dist_emit (a : A.birth ≤ m) (p q : Rep X (A ◇ A)) :
    dist (emit a p) (emit a q) = dist p q / √2 := by
  rw [emit_apply, dist_perform, shrink_succ]
  have := (shrink_pos m).ne'
  field_simp

section
variable [∀ A, Space (X A)] [∀ A, WSpace (X A)] [PreservesInterpolation X]

lemma wMap_emit (a : A.birth ≤ m) : WMap (emit (X := X) a) :=
  wMap_perform ..

lemma wMap_emit_symm (a : A.birth ≤ m) : WMap (emit (X := X) a).symm :=
  wMap_perform ..

end

lemma emit_put (a : A.birth ≤ m) (x : X ((A ◇ A).obj m)) :
    emit a (put (max_le a a) x) = put (ahead a 1) (run (A.next a) x) :=
  perform_put ..

lemma perform_emit (a : A.birth ≤ m) (b : B.birth ≤ n)
    (g : A.obj m ⇝ B.obj n) (p : Rep X (A ◇ A)) :
    perform a b g (emit a p) =
      emit b (perform (max_le a a) (max_le b b) (g ⨷ g) p) := by
  rw [← perform_advance a b g, emit_apply, emit_apply, ← perform_seq, ← perform_seq]
  rw [advance, self_seq_inv_cancel]

lemma perform_emit_ahead (a : A.birth ≤ m) (b : B.birth ≤ n)
    (g : A.obj m ⇝ B.obj n) (i : ℕ) (p : Rep X (A ◇ A)) :
    perform a b g (emit (ahead a i) p) =
      emit (ahead b i) (perform (max_le a a) (max_le b b) (g ⨷ g) p) := by
  rw [← perform_echo a b g i, ← perform_echo (A := A ◇ A) (B := B ◇ B) _ _ (g ⨷ g) i,
    perform_emit, echo_par a b a b]

lemma emit_run (g : A ⇝ B) (a : A.birth ≤ m) (b : B.birth ≤ m)
    (s : ∀ n, m ≤ n → Square (g.g n) (g.g (n+1))) (p : Rep X (A ◇ A)) :
    emit b (run (g ⨷ g) p) = run g (emit a p) := by
  rw [← perform_gate g a b s, perform_emit]
  rw [← perform_gate (g ⨷ g) (max_le a a) (max_le b b)
    (fun n h => (s n h).par (s n h))]

lemma Square.weave {C D : Reel R} :
    Square (A := (A ◇ B) ◇ C ◇ D) (B := (A ◇ C) ◇ B ◇ D) (n := n) weaveG weaveG := by
  change Square (A := join (join A B) (join C D)) (B := join (join A C) (join B D)) _ _
  intro _ _
  dsimp +instances only [join, weaveG, wakeG]
  circuit

lemma weave_next (a : A.birth ≤ m) (b : B.birth ≤ m) :
    weaveG ⨟ (A ◇ B).next (max_le a b) = A.next a ⨷ B.next b := by
  change weaveG ⨟ weaveG ⨟ A.next a ⨷ B.next b = A.next a ⨷ B.next b
  unfold weaveG wakeG
  circuit

lemma emit_weave (a : A.birth ≤ m) (b : B.birth ≤ m) (p : Rep X ((A ◇ A) ◇ B ◇ B)) :
    emit (A := A ◇ B) (max_le a b) (run weaveG p) =
      perform (max_le (max_le a a) (max_le b b)) (max_le (ahead a 1) (ahead b 1))
        (A.next a ⨷ B.next b) p := by
  rw [← perform_gate weaveG (max_le (max_le a a) (max_le b b))
    (max_le (max_le a b) (max_le a b)) (fun _ _ => Square.weave),
    emit_apply, ← perform_seq]
  rw [← weave_next a b]

lemma emit_pack (a : A.birth ≤ m) (b : B.birth ≤ m) (p : Rep X (A ◇ A)) (q : Rep X (B ◇ B)) :
    emit (A := A ◇ B) (max_le a b) (run weaveG (p ⊠ q)) =
      emit a p ⊠ emit b q := by
  rw [emit_weave]
  exact perform_par ..

lemma emit_congr (a : A.birth ≤ m) (b : A.birth ≤ n) (e : m = n) :
    emit (X := X) a = emit b := by cases e; rfl

lemma emit_emit (a : A.birth ≤ m) (mn : m ≤ n)
    (p : Rep X ((A ◇ A) ◇ A ◇ A)) :
    emit a (emit ((max_le a a).trans mn) p) =
      emit (ahead (a.trans mn) 1) (emit (max_le a a) (run weaveG p)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le mn
  rw [emit_weave, emit_congr (ahead (a.trans mn) 1) (ahead (ahead a 1) i) (by omega)]
  exact perform_emit_ahead (max_le a a) (ahead a 1) (A.next a) i p

lemma emit_put_dup (a : A.birth ≤ m) (x : X (A.obj m)) :
    emit a (put a x ⊠ put a x) = put a x := by
  rw [← put_pack, emit_put]
  exact put_tick ..

lemma emit_late (p : Rep X A) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ m in atTop, ∀ a : A.birth ≤ m, dist (emit a (p ⊠ p)) p < ε := by
  have h := (model_render p).tendsto
  have k := continuous_pack.tendsto (p,p) |>.comp (h.prodMk_nhds h)
  have l := (((tendsto_const_nhds (x := p ⊠ p)).dist k).div_const (√2)).add
    (h.dist (tendsto_const_nhds (x := p)))
  simp only [Function.comp_apply, dist_self, zero_div, add_zero] at l
  filter_upwards [l.eventually (gt_mem_nhds e)] with m hm a
  apply lt_of_le_of_lt (dist_triangle _ (put a (render p m)) _)
  rw [place_of_le a] at hm
  nth_rw 1 [← emit_put_dup a (render p m)]
  rwa [dist_emit]

end OAI.NumberTheory.Transcendence.PeriodBounds.Reel
