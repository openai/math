module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsModel

/-!
# Words in bar constructions

Word coordinates on the nerve of a monoid, with criterion for degeneracy.
For a commutative monoid, explicit word insertion formula for shuffle.
-/

@[expose] public section

noncomputable section

open CategoryTheory Simplicial Function

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open SC
open KTheory.Stable

namespace Words

variable {n k : ℕ}

/-! ## Words -/

section

variable {M N : Type} [Monoid M] [Monoid N]

abbrev B (M : Type) [Monoid M] := nerve (SingleObj M)

def segment (s : (B M) _⦋n⦌) {i j : Fin (n+1)} (h : i ≤ j) : M :=
  s.map (homOfLE h)

def letters (s : (B M) _⦋n⦌) (i : Fin n) : M :=
  segment s (show i.castSucc ≤ i.succ from Nat.le_succ _)

lemma letters_injective : Injective (letters (M := M) (n := n)) := by
  intro s t e
  refine ComposableArrows.ext (fun _ => rfl) (fun i hi => ?_)
  change letters s ⟨i,hi⟩ = 1 * letters t ⟨i,hi⟩ * 1
  rw [mul_one, one_mul]
  exact congrFun e ⟨i,hi⟩

lemma letters_surjective : Surjective (letters (M := M) (n := n)) := by
  induction n with
  | zero =>
    exact fun _ => ⟨ComposableArrows.mk₀ (SingleObj.star M), funext (fun i => Fin.elim0 i)⟩
  | succ n ih =>
    intro x
    obtain ⟨s,e⟩ := ih (fun i => x i.succ)
    refine ⟨ComposableArrows.precomp s (SingleObj.toEnd M (x 0)), funext (Fin.cases ?_ ?_)⟩
    · rfl
    · intro i
      exact congrFun e i

def write : (Fin n → M) → (B M) _⦋n⦌ :=
  surjInv letters_surjective

@[simp] lemma letters_write (x : Fin n → M) : letters (write x) = x :=
  surjInv_eq letters_surjective _

@[simp] lemma write_letters (s : (B M) _⦋n⦌) : write (letters s) = s :=
  letters_injective (letters_write _)

lemma write_map (f : M →* N) (x : Fin n → M) :
    (nerveMap f.toFunctor).app _ (write x) = write (f ∘ x) := by
  apply letters_injective
  change f ∘ letters (write x) = _
  rw [letters_write, letters_write]

lemma write_zero (x : Fin 0 → M) : write x = ComposableArrows.mk₀ (SingleObj.star M) :=
  letters_injective (Subsingleton.elim ..)

lemma write_one (x : Fin 1 → M) :
    write x = ComposableArrows.mk₁ (SingleObj.toEnd M (x 0)) := by
  apply letters_injective
  rw [letters_write]
  exact funext fun i => by rw [Subsingleton.elim i 0]; rfl

lemma single_letter (s : (B M) _⦋k⦌) (α : ⦋n⦌ ⟶ ⦋k⦌) (i : Fin n)
    (e : Sh.val α i.castSucc = Sh.val α i.succ) :
    letters ((B M).map α.op s) i = 1 := by
  have key {i j : Fin (k+1)} (h : i ≤ j) (e : i = j) : segment s h = 1 := by
    subst j; exact s.map_id i
  exact key _ e

lemma single_letter_step (s : (B M) _⦋k⦌) (α : ⦋n⦌ ⟶ ⦋k⦌) (i : Fin n) (j : Fin k)
    (hi : Sh.val α i.castSucc = j.castSucc) (hj : Sh.val α i.succ = j.succ) :
    letters ((B M).map α.op s) i = letters s j := by
  have key {a b : Fin (k+1)} (h : a ≤ b) (ha : a = j.castSucc) (hb : b = j.succ) :
      segment s h = letters s j := by subst a b; rfl
  exact key _ hi hj

lemma σ_letter (s : (B M) _⦋n⦌) (i : Fin (n+1)) :
    letters ((B M).σ i s) i = 1 :=
  single_letter s _ i ((Fin.predAbove_castSucc_self i).trans (Fin.predAbove_succ_self i).symm)

lemma write_degenerate (x : Fin (n+1) → M) (i : Fin (n+1)) (h : x i = 1) :
    write x = (B M).σ i (write (x ∘ i.succAbove)) := by
  apply letters_injective
  rw [letters_write]
  refine funext (Fin.succAboveCases i (by rw [h, σ_letter]) fun j => ?_)
  symm
  refine (single_letter_step _ (SimplexCategory.σ i) _ j ?_ ?_).trans (by rw [letters_write]; rfl)
  all_goals
    change i.predAbove _ = _
    ext
    simp only [Fin.predAbove, Fin.succAbove, Fin.lt_def, apply_dite Fin.val, apply_ite Fin.val,
      Fin.val_pred, Fin.coe_castPred, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

open Sh

def addFront (a : M) (x : Fin n → M) : Fin (n+1) → M := Fin.cons a x

def pull (α : ⦋n⦌ ⟶ ⦋k⦌) (x : Fin k → M) : Fin n → M :=
  letters ((B M).map α.op (write x))

lemma pull_id (x : Fin n → M) : pull (𝟙 _) x = x := by
  simp [pull]

lemma pull_comp {j : ℕ} (α : ⦋n⦌ ⟶ ⦋k⦌) (β : ⦋k⦌ ⟶ ⦋j⦌) (x : Fin j → M) :
    pull (α ≫ β) x = pull α (pull β x) := by
  unfold pull
  rw [write_letters, op_comp, (B M).map_comp]; rfl

lemma pull_tail (x : Fin (n+1) → M) (i : Fin n) :
    pull (SimplexCategory.δ 0) x i = x i.succ := by
  unfold pull
  rw [single_letter_step _ _ _ i.succ, letters_write]
  all_goals simp

lemma pull_stay (α : ⦋n⦌ ⟶ ⦋k⦌) (x : Fin k → M) (h : val α 0 = 0) :
    pull (stay α) x = addFront 1 (pull α x) := by
  refine funext (Fin.cases ?_ fun i => ?_)
  · rw [addFront, Fin.cons_zero, pull, single_letter]
    exact (stay_zero α).trans ((stay_succ α 0).trans h).symm
  · rw [addFront, Fin.cons_succ, ← pull_tail (pull _ _), ← pull_comp, δ_zero_stay]

lemma pull_step (α : ⦋n⦌ ⟶ ⦋k⦌) (a : M) (x : Fin k → M) (h : val α 0 = 0) :
    pull (step α) (addFront a x) = addFront a (pull α x) := by
  refine funext (Fin.cases ?_ fun i => ?_)
  · rw [pull, single_letter_step _ _ _ 0 (step_zero _) ((step_succ α 0).trans
      (congrArg _ h)), letters_write]; rfl
  · rw [← pull_tail (pull _ _), ← pull_comp, δ_zero_step, pull_comp,
      show pull (SimplexCategory.δ 0) (addFront a x) = x from funext fun j => by
        rw [pull_tail, addFront, Fin.cons_succ], addFront, Fin.cons_succ]

lemma pull_collapse (x : Fin 0 → M) : pull (collapse n) x = 1 :=
  funext fun i => single_letter _ (collapse n) i rfl

lemma addFront_mul (a b : M) (x y : Fin n → M) :
    addFront a x * addFront b y = addFront (a*b) (x*y) :=
  funext (Fin.cases rfl fun i => by simp [addFront])

/-! ## Bar basis -/

abbrev layer (M : Type) [Monoid M] (n : ℕ) : Type := (Chains M).E (-n)

def vec (x : Fin n → M) : layer M n :=
  single (B M) rfl (write x) 1

lemma vec_map (f : M →* N) (x : Fin n → M) :
    (chainsMap f).f (-n) (vec x) = vec (f ∘ x) := by
  change (chainMap _ _).f _ (single _ _ _ _) = single _ _ _ _
  rw [chainMap_single, write_map]

lemma vec_zero (x : Fin 0 → M) : vec x = vertex (SingleObj.star M) := by
  rw [vec, write_zero]; rfl

lemma vec_one (x : Fin 1 → M) : vec x = edge (SingleObj.toEnd M (x 0)) := by
  rw [vec, write_one]; rfl

lemma single_vec (s : (B M) _⦋n⦌) (q : ℚ) :
    single (B M) rfl s q = q • vec (letters s) := by
  rw [vec, write_letters, ← single_smul, smul_eq_mul, mul_one]

@[elab_as_elim]
lemma vec_induction {p : layer M n → Prop} (c : layer M n) (zero : p 0)
    (add : ∀ c d, p c → p d → p (c+d)) (smul : ∀ (q : ℚ) c, p c → p (q • c))
    (vec : ∀ x, p (vec x)) : p c :=
  chain_induction_at rfl c zero add (fun s q => (single_vec s q).symm ▸ smul q _ (vec _))

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def vecLift (f : (Fin n → M) → V) : layer M n →+ V :=
  (atomDesc (B M) fun s =>
    { toFun := (· • f (letters s)), map_zero' := zero_smul .., map_add' := fun _ _ => add_smul .. }
  ).comp (place _ rfl).symm.toAddMonoidHom

lemma vecLift_vec (f : (Fin n → M) → V) (x) : vecLift f (vec x) = f x := by
  rw [vec, vecLift, AddMonoidHom.comp_apply, ← place_atom]
  change atomDesc _ _ ((place _ _).symm ((place _ _) _)) = _
  rw [AddEquiv.symm_apply_apply, atomDesc_atom]
  exact (one_smul ℚ _).trans (congrArg f (letters_write x))

def front (a : M) : layer M n →+ layer M (n+1) :=
  vecLift fun x => vec (addFront a x)

lemma front_vec (a : M) (x : Fin n → M) : front a (vec x) = vec (addFront a x) :=
  vecLift_vec _ _

end

/-! ## Insertion recursion -/

variable {M : Type} [CommMonoid M]

lemma mul_vec {l : ℕ} (h : k+l=n) (x : Fin k → M) (y : Fin l → M) :
    (barMul M).f (by omega) (vec x) (vec y) =
      sh h (fun α β => vec (pull α x * pull β y)) := by
  unfold barMul barPair Product.over vec
  rw [Product.pair_single _ _ _ _ _ h]
  refine congrArg _ (funext fun α => funext fun β => ?_)
  have e := write_letters ((nerveProduct (mulFunctor M)).app
    ((B M).map α.op (write x)) ((B M).map β.op (write y)))
  change write (pull α x * pull β y) = _ at e
  rw [e, show AddMonoidHom.mul (1:ℚ) 1 = 1 from one_mul _]

def edgeMul (a : M) : layer M n →+ layer M (n+1) :=
  (barMul M).f (by omega) (edge (SingleObj.toEnd M a))

lemma edgeMul_zero (a : M) (x : Fin 0 → M) :
    edgeMul a (vec x) = vec (addFront a x) := by
  rw [edgeMul, vec_zero, vec_one]
  exact barMul_vertex_right _ _

lemma edgeMul_sh (a : M) (x : Fin n → M) :
    edgeMul a (vec x) =
      sh (Nat.add_comm (0+1) n) (fun α β => vec (pull α (addFront a 1) * pull β x)) := by
  rw [← mul_vec, vec_one]
  rfl

lemma edgeMul_succ (a b : M) (x : Fin n → M) :
    edgeMul a (vec (addFront b x)) =
      vec (addFront a (addFront b x)) - front b (edgeMul a (vec x)) := by
  rw [edgeMul_sh, edgeMul_sh, sh_succ, sh_zero_left, map_sh,
    pull_step _ _ _ (by simp), pull_stay _ _ rfl, addFront_mul, pull_collapse, pull_id,
    one_mul, mul_one, show Cx.sign ((0+1:ℕ):ℤ) = -1 by simp, neg_one_smul, ← sub_eq_add_neg]
  refine congrArg _ (sh_congr _ ?_)
  intro α β ha hb
  rw [front_vec, pull_stay _ _ ha, pull_step _ _ _ hb, addFront_mul, one_mul]

/-! ## Symbol cycles -/

def symbol : {n : ℕ} → (Fin n → M) → layer M n
  | 0, _ => vertex (SingleObj.star M)
  | _+1, x => (barMul M).f (by omega) (reducedEdge (x 0)) (symbol (x ∘ Fin.succ))

lemma symbol_addFront (a : M) (x : Fin n → M) :
    symbol (addFront a x) = edgeMul a (symbol x) - edgeMul 1 (symbol x) := by
  rw [symbol, show addFront a x ∘ Fin.succ = x by ext; simp [addFront], reducedEdge, map_sub]
  rfl

lemma cycle_symbol (x : Fin n → M) : (Chains M).Cycle (symbol x) := by
  induction n with
  | zero => exact cycle_vertex _
  | succ n ih =>
    rw [symbol]
    exact Cx.Pairing.cycle _ _ (cycle_reducedEdge _) (ih _)

lemma symbol_map {N : Type} [CommMonoid N] (f : M →* N) (x : Fin n → M) :
    (chainsMap f).f _ (symbol x) = symbol (f ∘ x) := by
  induction n with
  | zero => exact barMap_vertex _ _
  | succ n ih =>
    rw [symbol, symbol, barMul_maps f _ _ _, ih, chainsMap_reducedEdge]
    rfl

lemma symbol_one (x : Fin 1 → M) : symbol x = reducedEdge (x 0) := by
  rw [symbol, symbol]
  exact barMul_vertex_right _ _

lemma symbol_eq_zero (x : Fin n → M) (i : Fin n) (h : x i = 1) : symbol x = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [symbol]
    cases i using Fin.cases with
    | zero => rw [h, reducedEdge_one, AddMonoidHom.map_zero]; rfl
    | succ i => rw [ih _ i h, map_zero]

lemma symbol_loop (x : Fin (n+1) → M) :
    symbol x = (barLoop (x 0)).f _ (Cx.shift.mk (by omega) (symbol (x ∘ Fin.succ))) := by
  rw [symbol, barLoop_f]
  have e : ∀ {i} (h : -1+i = -((n+1:ℕ):ℤ)) (k : -((n+1:ℕ):ℤ)+1=i) (z),
      (barMul M).f h (reducedEdge (x 0)) z =
        (barMul M).f (by omega) (reducedEdge (x 0)) (Cx.shift.val (Cx.shift.mk k z)) := by
    rintro _ _ rfl z
    rfl
  exact e _ _ _

end Words
end OAI.NumberTheory.Transcendence.MixedTate.DAK
