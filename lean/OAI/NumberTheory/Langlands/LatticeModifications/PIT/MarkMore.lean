module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Roll
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-!
# Marked tests, union step
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter Topology

variable {I : Type} {s : Station I} {x y : Qty} {A B Y : I → Tokens} {m : I → Marker}
variable {u v : I → Qty}

theorem Near.from_approach (h : Approaches s.U s.F u x) (p : 0 ≤ s.pad) :
    Near s u x where
  supports := h.supports
  current := h.current
  le := h.le
  upper c _ he :=
    (tendsto_pi_nhds.mp h.tendsto c).eventually (ge_mem_nhds
      (lt_add_of_le_of_pos (le_add_of_nonneg_right p) he))

theorem Near.to_approach (h : Near s u x) (p : s.pad = 0) :
    Approaches s.U s.F u x where
  supports := h.supports
  current := h.current
  le := h.le
  tendsto := by
    apply tendsto_pi_nhds.mpr
    intro c
    refine tendsto_order.2 ⟨fun b l => h.le.mono fun _ k => l.trans_le (k c),?_⟩
    intro b l
    obtain ⟨m,t,e⟩ := exists_between l
    filter_upwards [h.upper c _ (sub_pos.mpr t)] with i k
    rw [p,add_zero,add_sub_cancel] at k
    exact k.trans_lt e

theorem Near.plus_approach (h : Near s u x) (k : Approaches s.U s.F v y) :
    Near s (fun i => u i + v i) (x+y) where
  supports := h.supports.add k.supports
  current := (h.current.and k.current).mono fun _ p => p.1.add p.2
  le := (h.le.and k.le).mono fun _ p => add_le_add p.1 p.2
  upper c ε he := by
    have e := half_pos he
    have t : ∀ᶠ i in s.U.f, v i c ≤ y c + ε/2 :=
      (tendsto_pi_nhds.mp k.tendsto c).eventually (ge_mem_nhds (lt_add_of_pos_right _ e))
    filter_upwards [h.upper c _ e,t] with i a b
    rw [Pi.add_apply, Pi.add_apply]
    linarith

theorem white_larger {F : Face} (h : F.White x)
    (k : F.supports y) (l : x ≤ y) : F.White y where
  supports := k
  nonneg := h.nonneg.trans l
  positive s p := by
    obtain ⟨j,e⟩ := h.positive s p
    exact ⟨j,e.trans_le (l _)⟩

theorem white_more {F : Face} (h : F.White x)
    (k : F.supports y) (l : 0 ≤ y) : F.White (x+y) :=
  white_larger h (h.supports.add k) (le_add_of_nonneg_right l)

theorem Mark.more (h : Mark s x A m) (f : Fits s A m Y)
    (a : Allowed s.U s.K s.F Y)
    (w : Approaches s.U s.F (fun i => (Y i).width) y)
    (l : s.F.White (x+y))
    (t : s.trim (fun i => A i ∪ Y i)) :
    Mark s (x+y) (fun i => A i ∪ Y i) m where
  white := l
  width := (h.width.plus_approach w).congr_width
    (f.disj.mono fun _ d => (Tokens.width_union d).symm)
  allowed := h.allowed.union a
  marked := (h.marked.and f.before).mono fun _ ⟨⟨k,p⟩,b⟩ => ⟨k.union b,p⟩
  gate := h.gate
  trim := t

theorem OrdMark.more (h : OrdMark s x A m) (f : Fits s A m Y)
    (a : Allowed s.U s.K s.F Y)
    (w : Approaches s.U s.F (fun i => (Y i).width) y)
    (p : ∀ᶠ i in s.U.f, (Y i).Plain)
    (t : s.trim (fun i => A i ∪ Y i)) :
    OrdMark s (x+y) (fun i => A i ∪ Y i) m where
  toMark := by
    have k : 0 ≤ y := ge_of_tendsto w.tendsto (p.mono fun _ q => q.nonneg)
    exact h.toMark.more f a w (white_more h.white w.supports k) t
  plain := (h.plain.and p).mono fun _ q => q.1.union q.2

theorem OrdMark.step (h : OrdMark s x A m) (f : Fits s A m Y)
    (k : Steps s y Y) (a : s.F.supports y)
    (t : s.trim (fun i => A i ∪ Y i)) :
    OrdMark s (x+y) (fun i => A i ∪ Y i) m :=
  h.more f k.allowed ((Approaches.const a).congr (k.width.mono fun _ e => e.symm))
    (k.terms.mono fun _ p => p.1) t

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
