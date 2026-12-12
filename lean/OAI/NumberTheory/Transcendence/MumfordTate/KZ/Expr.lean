module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.AlgorithmDefs
public import OAI.NumberTheory.Transcendence.Eff.Arithmetic

/-!
# Computing postfix expressions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ.Relations

open Effective

universe u v

@[effect] theorem can_mapM_option :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β], INPUT f : α → Option β,
      INPUT xs : List α, getE (xs.mapM f)) := by
  eff_intro α β _ _ f
  eff_list_induction x xs _
  · rw [List.mapM_nil]; eff
  · rw [List.mapM_cons]; eff

private theorem can_foldlM_option_aux :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β], INPUT f : β → α → Option β,
      INPUT xs : List α, getE (fun z => xs.foldlM f z)) := by
  eff_intro α β _ _ f
  eff_list_induction x xs _ <;> eff_intro z
  · rw [List.foldlM_nil]; eff
  · rw [List.foldlM_cons]; eff

@[effect] theorem can_foldlM_option :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      INPUT (f : β → α → Option β) (xs : List α) (z : β), getE (xs.foldlM f z)) := by
  eff [can_foldlM_option_aux]

@[effect] theorem can_step :
    Can (ALL (K : Type u) [Field K] [ERep K],
      fieldOps K ⟶ₑ decEqE K ⟶ₑ getE (@step K _)) := by
  eff_intro K _ _ _ _ x s i
  unfold step
  eff_expand
  eff

@[effect] theorem can_eval :
    Can (ALL (K : Type u) [Field K] [ERep K],
      fieldOps K ⟶ₑ decEqE K ⟶ₑ getE (@eval K _)) := by
  eff_intro K _ _ _ _ x e
  unfold eval
  eff_expand
  eff

/-! ## All field expressions can be written in this syntax -/

variable {K : Type*} [Field K]

/-- An expression behaving as a well-formed expression with result `z` on the tuple `x`,
including the case `z = none` (undefined). -/
def Represents (x : List K) (e : Expr) (z : Option K) : Prop :=
  ∀ s, e.foldlM (step x) s = z.map (· :: s)

namespace Represents
variable {x : List K} {e f : Expr} {z w : Option K}

lemma result (h : Represents x e z) : eval x e = z := by
  unfold eval; rw [h]; cases z <;> rfl

lemma var (x : List K) (i : ℕ) : Represents x [i+6] x[i]? := by
  intro s; simp [step]

lemma zero (x : List K) : Represents x [0] (some 0) := by intro s; simp [step]
lemma one (x : List K) : Represents x [1] (some 1) := by intro s; simp [step]

lemma op (h : Represents x e z) (h' : Represents x f w) (i : ℕ)
    (g : K → K → Option K)
    (hg : ∀ a b s, step x (b :: a :: s) i = (g a b).map (· :: s)) :
    Represents x (e ++ f ++ [i]) (z.bind fun a => w.bind (g a)) := by
  intro s
  unfold Represents at h h'
  simp only [List.foldlM_append, h, h']
  cases z <;> cases w <;> simp [hg]

lemma add (h : Represents x e z) (h' : Represents x f w) :
    Represents x (e ++ f ++ [2]) (z.bind fun a => w.bind fun b => some (a + b)) :=
  h.op h' _ _ (by simp [step])

lemma sub (h : Represents x e z) (h' : Represents x f w) :
    Represents x (e ++ f ++ [3]) (z.bind fun a => w.bind fun b => some (a - b)) :=
  h.op h' _ _ (by simp [step])

lemma mul (h : Represents x e z) (h' : Represents x f w) :
    Represents x (e ++ f ++ [4]) (z.bind fun a => w.bind fun b => some (a * b)) :=
  h.op h' _ _ (by simp [step])

open scoped Classical in
lemma div (h : Represents x e z) (h' : Represents x f w) :
    Represents x (e ++ f ++ [5])
      (z.bind fun a => w.bind fun b => if b = 0 then none else some (a/b)) :=
  h.op h' _ _ (by intros; rw [step]; split <;> simp)

end Represents

/-- Request all variables for the tuple itself. -/
def allVars (n : ℕ) : List Expr := (List.finRange n).map fun i => [i.val+6]

lemma eval_allVars (x : List K) :
    (allVars x.length).mapM (eval x) = some x := by
  have aux (l : List (Fin x.length)) :
      (l.map fun i => [i.val+6]).mapM (eval x) = some (l.map x.get) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.mapM_cons, ih, (Represents.var x i).result]
      simp
  simpa [allVars] using aux (List.finRange _)

end OAI.NumberTheory.Transcendence.KZ.Relations
