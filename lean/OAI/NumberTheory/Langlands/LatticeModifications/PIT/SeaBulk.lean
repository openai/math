module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TrimRig
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Respool
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Loading blocks of steps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I : Type} {s : Station I} {C D Z W : I → Tokens} {x y : Qty}

/-- Add cargo. -/
def moreCargo (C Z : I → Tokens) (i : I) := C i ∪ Z i

local infixl:65 " ⋒ " => moreCargo

theorem moreCargo_assoc (A B C : I → Tokens) :
    A ⋒ B ⋒ C = A ⋒ (B ⋒ C) :=
  funext fun _ => Finset.union_assoc ..

namespace SeaNow

theorem empty (s : Station I) (C) : SeaNow s C 0 (fun _ => ∅) :=
  ⟨.empty s, by simp⟩

theorem dropped (h : SeaNow s C x Z) (e : ∀ᶠ i in s.U.f, D i ⊆ C i) :
    SeaNow s D x Z := ⟨h.toBillow, (h.fresh.and e).mono fun _ g => g.1.mono_left g.2⟩

theorem keep (h : SeaNow s C x Z) (e : ∀ᶠ i in s.U.f, Disjoint (W i) (Z i)) :
    SeaNow s (C ⋒ W) x Z :=
  ⟨h.toBillow, (h.fresh.and e).mono fun _ g => Finset.disjoint_union_left.mpr g⟩

theorem add (h : SeaNow s C x Z) (k : SeaNow s (C ⋒ Z) y W) :
    SeaNow s C (x+y) (Z ⋒ W) where
  supp := h.supp.add k.supp
  nonneg := add_nonneg h.nonneg k.nonneg
  width := by
    filter_upwards [h.width,k.width,k.fresh] with i a b d
    rw [moreCargo, Tokens.width_union (Finset.disjoint_union_left.mp d).2,a,b]
  allowed := h.allowed.union k.allowed
  spare := h.spare.union k.spare
  plain := (h.plain.and k.plain).mono fun _ a t h => (Finset.mem_union.mp h).elim (a.1 t) (a.2 t)
  slow := (h.slow.and k.slow).mono fun _ a m p q r t h =>
    (Finset.mem_union.mp h).elim (a.1 m p q r t) (a.2 m p q r t)
  fresh := (h.fresh.and k.fresh).mono fun _ d => Finset.disjoint_union_right.mpr
    ⟨d.1,(Finset.disjoint_union_left.mp d.2).1⟩

theorem fits {m} (h : SeaNow s C x Z) (k : Mark s y W m)
    (e : ∀ᶠ i in s.U.f, W i ⊆ C i) : Fits s W m Z where
  disj := (h.dropped e).fresh
  before := by
    filter_upwards [h.slow,k.allowed.valid,k.marked,k.gate] with i l v b g
    exact l _ b.2 (b.1.1.trans v) g

theorem load {m} (h : SeaNow s C x Z) (a : s.Adjusted)
    (k : OrdMark s y W m) (e : ∀ᶠ i in s.U.f, W i ⊆ C i) (b : RoleSpare s.U C) :
    OrdMark s (y+x) (W ⋒ Z) m := by
  refine k.more (h.fits k.toMark e) h.allowed ?_ h.plain (a.trim _ ((b.mono e).union h.spare))
  exact ⟨h.supp,h.width.mono fun _ q => by rw [q]; exact h.supp,
    h.width.mono fun _ q => q.ge, tendsto_const_nhds.congr' (EventuallyEq.symm h.width)⟩

end SeaNow

variable {J : Type} {Y : J → I → Tokens}

/-- Simultaneous extra loads. -/
structure SeaBulk (s : Station I) (C : I → Tokens) (x : Qty)
    (Y : J → I → Tokens) : Prop where
  load j : SeaNow s C x (Y j)
  disj : ∀ᶠ i in s.U.f, Pairwise (fun j k => Disjoint (Y j i) (Y k i))

namespace SeaBulk

theorem sub (h : SeaBulk s C x Y) {L : Type} (f : L → J) (k : Function.Injective f) :
    SeaBulk s C x (fun l => Y (f l)) :=
  ⟨fun _ => h.load _, h.disj.mono fun _ p _ _ g => p (k.ne g)⟩

/-- Final piece still goes on. -/
theorem final (h : SeaBulk s C x Y) {j} {r : Finset J} (e : j ∉ r) :
    SeaNow s (C ⋒ (fun i => r.biUnion (Y · i))) x (Y j) :=
  (h.load j).keep (h.disj.mono fun _ p =>
    (Finset.disjoint_biUnion_left ..).mpr fun _ hk => p (ne_of_mem_of_not_mem hk e))

theorem total (h : SeaBulk s C x Y) (r : Finset J) :
    SeaNow s C (r.card • x) (fun i => r.biUnion (Y · i)) := by
  classical
  induction r using Finset.induction_on with
  | empty => simpa using SeaNow.empty s C
  | @insert j r e ih =>
    rw [Finset.card_insert_of_notMem e,succ_nsmul]
    have eq : (fun i => (insert j r).biUnion (Y · i)) =
        (fun i => r.biUnion (Y · i)) ⋒ Y j :=
      funext fun _ => (Finset.biUnion_insert ..).trans (Finset.union_comm ..)
    rw [eq]
    exact ih.add (h.final e)

variable {n : ℕ}

theorem whole {Y : Fin n → I → Tokens} (h : SeaBulk s C x Y) :
    SeaNow s C (n • x) (full Y) := by unfold full; simpa using h.total Finset.univ

theorem piece {Y : Fin (n+1) → I → Tokens} (h : SeaBulk s C x Y) (j) :
    SeaNow s C (n • x) (partialAt Y j) := by
  unfold partialAt
  simpa [Finset.card_erase_of_mem] using h.total (Finset.univ.erase j)

theorem union {Y : J × Fin n → I → Tokens} (h : SeaBulk s C x Y) :
    SeaBulk s C (n • x) (fun j => full (fun k => Y (j,k))) :=
  ⟨fun _ => (h.sub _ (fun _ _ e => congrArg Prod.snd e)).whole,
    h.disj.mono fun _ p _ _ d => (Finset.disjoint_biUnion_left ..).mpr fun _ _ =>
      (Finset.disjoint_biUnion_right ..).mpr fun _ _ => p (fun e => d (congrArg Prod.fst e))⟩

theorem fin (h : s.Adjusted) (t : StepWidth s x) (b : RoleSpare s.U C) (n) :
    ∃ Y : Fin n → I → Tokens, SeaBulk s C x Y ∧ ∀ j, Steps s x (Y j) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0,⟨fun i => i.elim0,.of_forall fun _ i => i.elim0⟩,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨Y,a,g⟩ := ih
    obtain ⟨Z,z,k,e⟩ := h.refills x t.1 t.2 _ (b.union a.whole.spare)
    refine ⟨Fin.cons Z Y, ⟨?_,?_⟩,?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => by simpa using a.load i) i
      exact ⟨⟨t.1,t.2,k.width,k.allowed,k.terms.mono (fun _ g => g.1),z,
        e.mono (fun _ g => g.2)⟩, e.mono fun _ d => (Finset.disjoint_union_left.mp d.1).1⟩
    · filter_upwards [a.disj,e] with i d e j l
      have m := (Finset.disjoint_biUnion_left ..).mp (Finset.disjoint_union_left.mp e.1).2
      cases j using Fin.cases <;> cases l using Fin.cases <;> simp only [Fin.cons_zero,
        Fin.cons_succ] <;> intro n
      · exact False.elim (n rfl)
      · exact (m _ (Finset.mem_univ _)).symm
      · exact m _ (Finset.mem_univ _)
      · exact d (fun q => n (congrArg _ q))
    · intro i
      cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
      · exact k
      · exact g _

theorem family (h : s.Adjusted) (t : StepWidth s x) (b : RoleSpare s.U C)
    (J : Type) [Fintype J] :
    ∃ Y : J → I → Tokens, SeaBulk s C x Y ∧ ∀ j, Steps s x (Y j) := by
  obtain ⟨Y,a,g⟩ := fin h t b (Fintype.card J)
  exact ⟨_,a.sub _ (Fintype.equivFin J).injective, fun _ => g _⟩

end SeaBulk

theorem moreCargo_full {n} (Y : Fin n → I → Tokens) (j) :
    partialAt Y j ⋒ Y j = full Y := by
  funext i
  rw [moreCargo, Finset.union_comm,partialAt,
    ← Finset.biUnion_insert (t := (Y · i)) (a := j), Finset.insert_erase (Finset.mem_univ _)]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
