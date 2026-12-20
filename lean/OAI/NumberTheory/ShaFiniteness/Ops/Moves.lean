module

public import OAI.NumberTheory.ShaFiniteness.Flags.Levels
public import OAI.NumberTheory.ShaFiniteness.Tape.History

/-!
# Grid moves

At each vertical place above `p` take one move per gap, in increasing
order of scores. `g.moves Q` uses the chain of cuts from a tuple `Q` of
flags. `g.rounds f` uses any supplied cuts. We fix an order of the
places independent of cuts.

Used both for vertical-lattice and slot consequences.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Levels

open OAI.NumberTheory.HeckeWeil.AR

variable {K : Type} [Field K] (g : Levels) {p : Nat.Primes} {L M : Type*}
variable (f : VPlace K p → Fin g.n → L)

def step (v : VPlace K p) (i : Fin g.n) : Move K L where
  v := ⟨p, v⟩
  d := g.jump i
  nonneg := (g.jump_pos i).le
  X := f v i

@[simp] lemma step_v (v i) : (g.step f v i).v = ⟨p, v⟩ := rfl
@[simp] lemma step_d (v i) : (g.step f v i).d = g.jump i := rfl
@[simp] lemma step_X (v i) : (g.step f v i).X = f v i := rfl

variable [NumberField K]

/-- One move at each place for the given gap. -/
def burst (i : Fin g.n) : History K L :=
  Finset.univ.toList.map fun v => g.step f v i

lemma mem_burst {m i} : m ∈ g.burst f i ↔ ∃ v, m = g.step f v i := by
  simp [burst, eq_comm]

/-- All moves through the given grid index. -/
def rush (j : Fin (g.n + 1)) : History K L :=
  (((List.ofFn (g.burst f)).take j.val).reverse).flatten

@[simp] lemma rush_zero : g.rush f 0 = [] := by simp [rush]

lemma rush_succ (i : Fin g.n) :
    g.rush f i.succ = g.burst f i ++ g.rush f i.castSucc := by
  simp [rush, List.take_succ_eq_append_getElem
    (show i.val < (List.ofFn (g.burst f)).length from by simp)]

def rounds : History K L := g.rush f (.last _)

lemma rounds_eq : g.rounds f = (List.ofFn (g.burst f)).reverse.flatten := by
  rw [rounds, rush, List.take_of_length_le (by simp)]

lemma mem_rounds {m} : m ∈ g.rounds f ↔ ∃ v i, m = g.step f v i := by
  rw [rounds_eq]
  rw [exists_comm]
  simp [mem_burst]

lemma burst_subset (i) : g.burst f i ⊆ g.rounds f := by
  intro m hm
  obtain ⟨v,rfl⟩ := (g.mem_burst f).mp hm
  exact (g.mem_rounds f).mpr ⟨v, i, rfl⟩

lemma rush_subset (j) : g.rush f j ⊆ g.rounds f := by
  rw [rounds_eq]
  exact ((List.take_sublist ..).reverse.flatten).subset

@[simp] lemma on_rounds (P : L → Prop) :
    (g.rounds f).On P ↔ ∀ v i, P (f v i) := by
  constructor
  · intro h v i
    exact h _ ((g.mem_rounds f).mpr ⟨v, i, rfl⟩)
  · intro h m hm
    obtain ⟨v, i, rfl⟩ := (g.mem_rounds f).mp hm
    exact h v i

lemma rounds_at : (g.rounds f).At (fun w => w.1 = p) := by
  intro m hm
  obtain ⟨v, i, rfl⟩ := (g.mem_rounds f).mp hm
  rfl

lemma instCut_rounds (a : L → M) :
    (g.rounds f).instCut a = g.rounds (fun v i => a (f v i)) := by
  rw [rounds_eq, rounds_eq]
  simp only [History.instCut, List.map_flatten, List.map_reverse, List.map_ofFn, burst,
    Function.comp_def, List.map_map]
  rfl

lemma sum_rounds {A : Type*} [AddCommMonoid A] (a : Move K L → A) :
    ((g.rounds f).map a).sum = ∑ v, ∑ i, a (g.step f v i) := by
  rw [rounds_eq, Finset.sum_comm]
  simp only [List.map_flatten, List.sum_flatten, List.map_reverse, List.map_ofFn, List.sum_reverse,
    List.sum_ofFn, burst, Function.comp_apply, List.map_map, Finset.sum_map_toList]

lemma cost_rounds : (g.rounds f).cost = g.hi - g.lo := by
  simp only [History.cost, sum_rounds, Move.cost, step_d, step_v, ← Finset.mul_sum, sum_jump,
    ← Finset.sum_mul, VPlace.sum_weight, one_mul]

/-- Single out the move at one place. -/
lemma burst_split (i) (v : VPlace K p) :
    ∃ A B : History K L,
      g.burst f i = A ++ g.step f v i :: B ∧
      A.At (· ≠ ⟨p, v⟩) ∧ B.At (· ≠ ⟨p, v⟩) := by
  let h := fun w => g.step f w i
  have skips (l : List (VPlace K p)) (hl : v ∉ l) :
      History.At (· ≠ ⟨p, v⟩) (l.map h) := by
    intro m hm
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
    simpa [h] using show w ≠ v from fun e => hl (e ▸ hw)
  obtain ⟨l, r, e⟩ := List.append_of_mem (show v ∈ Finset.univ.toList by simp)
  have nd := Finset.nodup_toList (Finset.univ : Finset (VPlace K p))
  rw [e, List.nodup_append, List.nodup_cons] at nd
  refine ⟨l.map h, r.map h, ?_,
    skips _ (fun hl => nd.2.2 v hl v List.mem_cons_self rfl), skips _ nd.2.1.1⟩
  rw [burst, e, List.map_append, List.map_cons]

variable {X : Type*} [Flags X] (Q : VPlace K p → X)

def moves : History K (Obj X) := g.rounds (fun v => g.sample (Q v))

@[simp] lemma on_moves (P : Obj X → Prop) :
    (g.moves Q).On P ↔ ∀ v (i : Fin g.n), P (cut (Q v) (g i.succ)) := g.on_rounds _ P

lemma moves_at : (g.moves Q).At (fun w => w.1 = p) := g.rounds_at _

lemma instCut_moves (a : Obj X → M) :
    (g.moves Q).instCut a = g.rounds (fun v i => a (cut (Q v) (g i.succ))) :=
  g.instCut_rounds _ a

lemma cost_moves : (g.moves Q).cost = g.hi - g.lo := g.cost_rounds _

end OAI.NumberTheory.ShaFiniteness.Levels
