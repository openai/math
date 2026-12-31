module

public import OAI.NumberTheory.Langlands.LatticeModifications.Weaver
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Pile of labels: n fixed compartments in front of other compartments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands


namespace Lab

variable {K : LabelKit} {ι : Type*}

/-- Prepend n identical compartments E to a label. -/
def pile (E L : Lab K) : ℕ → Lab K
  | 0 => L
  | n+1 => E.prod (pile E L n)

namespace Parts

variable {L : Lab K} {A : ι → Lab K}
  (p : Parts L A) (E : Lab K)

/-- Auxiliary (zero). -/
def pileZero : Parts L (Sum.elim (fun _ : Fin 0 => E) A) where
  get
    | .inl x => x.elim0
    | .inr i => p.get i
  isMap
    | .inl x => x.elim0
    | .inr i => p.isMap i
  bij := by
    refine ⟨fun x y h => p.eq_of_get_eq (fun i => congrFun h (.inr i)), ?_⟩
    intro x
    obtain ⟨y, hy⟩ := p.bij.2 (fun i => x (.inr i))
    refine ⟨y, funext ?_⟩
    rintro (j|i)
    · exact j.elim0
    · exact congrFun hy i

/-- Auxiliary (successor). -/
def pileSucc {E : Lab K} {n : ℕ} (q : Parts L (Sum.elim (fun _ : Fin n => E) A)) :
    Parts (E.prod L) (Sum.elim (fun _ : Fin (n+1) => E) A) where
  get
    | .inl j => fun x => Fin.cases x.1 (fun k => q.get (.inl k) x.2) j
    | .inr i => fun x => q.get (.inr i) x.2

  isMap := by
    rintro (j|i)
    · induction j using Fin.cases with
      | zero => exact .fst ..
      | succ j => exact (q.isMap (.inl j)).comp (.snd ..)
    · exact (q.isMap (.inr i)).comp (.snd ..)
  bij := by
    constructor
    · intro x y h
      refine Prod.ext (congrFun h (.inl 0)) (q.eq_of_get_eq ?_)
      rintro (j|i)
      · exact congrFun h (.inl j.succ)
      · exact congrFun h (.inr i)
    · intro x
      obtain ⟨y, hy⟩ := q.bij.2 (fun
        | .inl j => x (.inl j.succ)
        | .inr i => x (.inr i))
      refine ⟨(x (.inl 0), y), funext ?_⟩
      rintro (j|i)
      · induction j using Fin.cases with
        | zero => rfl
        | succ j => exact congrFun hy (.inl j)
      · exact congrFun hy (.inr i)

/-- Piled product coordinates. -/
def pile : (n : ℕ) → Parts (Lab.pile E L n) (Sum.elim (fun _ : Fin n => E) A)
  | 0 => pileZero p E
  | n+1 => pileSucc (pile n)

end Parts

end Lab

namespace LatticeModifications.Weaver

variable {K : LabelKit} {ι : Type*} {D : Lab K → Type*}
  (G : Weaver D) {L E : Lab K} {A : ι → Lab K}

def heap {α : Type*} (x : D L) (w : α → D E) :
    (xs : List α) → D (E.pile L xs.length)
  | [] => x
  | a :: xs => G.mul (w a) (heap x w xs)

variable [Fintype ι]

lemma weave_pileZero (p : Lab.Parts L A) (E : Lab K)
    (x : ∀ i, D (Sum.elim (fun _ : Fin 0 => E) A i)) :
    G.weave (p.pileZero E) x = G.weave p (fun i => x (.inr i)) := by
  apply G.tile_injective Function.surjective_id
  erw [tile_weave, tile_weave, Fintype.prod_sum_type, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  rfl

lemma weave_pileSucc {n : ℕ} (q : Lab.Parts L (Sum.elim (fun _ : Fin n => E) A))
    (x : ∀ i, D (Sum.elim (fun _ : Fin (n+1) => E) A i)) :
    G.weave q.pileSucc x =
    G.mul (x (.inl 0)) (G.weave q (fun
       | .inl j => x (.inl j.succ)
       | .inr i => x (.inr i))) := by
  apply G.tile_injective Function.surjective_id
  erw [tile_weave, tile_mulPayload, tile_weave, Fintype.prod_sum_type, Fin.prod_univ_succ,
      mul_assoc, Fintype.prod_sum_type]
  rfl

variable {α : Type*}

lemma weave_pile (p : Lab.Parts L A) (z : ∀ i, D (A i))
    (w : α → D E) (xs : List α) (x : ∀ i, D (Sum.elim (fun _ : Fin xs.length => E) A i))
    (he : ∀ j, x (.inl j) = w (xs.get j))
    (ha : ∀ i, x (.inr i) = z i) :
    G.weave (p.pile E xs.length) x = G.heap (G.weave p z) w xs := by
  induction xs with
  | nil => exact (G.weave_pileZero p E x).trans (congrArg (G.weave p) (funext ha))
  | cons a xs ih =>
      exact (G.weave_pileSucc (p.pile E xs.length) x).trans
        (congrArg₂ G.mul (he 0) (ih _ (fun j => he j.succ) ha))

end LatticeModifications.Weaver

variable {K : LabelKit} {ι : Type*} {L : Lab K} {A B : ι → Lab K}

def Lab.Parts.rename (p : Lab.Parts L A) (h : ∀ i, A i = B i) : Lab.Parts L B :=
  (funext h) ▸ p

lemma LatticeModifications.Weaver.weave_rename {D : Lab K → Type*} (G : Weaver D)
    [Fintype ι] (p : Lab.Parts L A) (h : ∀ i, A i = B i)
    (x : ∀ i, D (A i)) (y : ∀ i, D (B i)) (he : ∀ i, HEq (x i) (y i)) :
    G.weave (p.rename h) y = G.weave p x := by
  cases funext h
  exact congrArg (G.weave p) (funext fun i => (eq_of_heq (he i)).symm)

end OAI.NumberTheory.Langlands
