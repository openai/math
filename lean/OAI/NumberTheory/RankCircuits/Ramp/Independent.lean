module
-- OAI.NumberTheory.EllipticRank: trim; imports and namespace; incorporate needed Lineup lemmas.

public import OAI.NumberTheory.RankCircuits.Ramp.Trial

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Bands

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack
set_option synthInstance.maxSize 4096

theorem cut_indep {P X Y I : Type} [Finite P] [Nonempty P]
    [Finite I] {T : I → Type} [∀ i, Finite (T i)] [∀ i, Nonempty (T i)]
    (z : P → (i : I) → T i) (hz : Uniform z)
    (s : I → Prop) {x : P → X} {y : P → Y}
    (hx : ∀ p q, (∀ i, s i → z p i = z q i) → x p = x q)
    (hy : ∀ p q, (∀ i, ¬ s i → z p i = z q i) → y p = y q) :
    Indep x y :=
  (Mutual.of_uniform (X:=fun i p => z p i) hz {i | s i}).of
    (fun p q e => hx p q (fun i h => congrFun e ⟨i,h⟩))
    (fun p q e => hy p q (fun i h => congrFun e ⟨i,h⟩))

open Hearth
variable {E : EC.Env} (o : ReadPerm E)
@[internal] def letterAt (r : Row) : Packet E ⟶ᵢ Letter E (rowLevel r) :=
  opack fun p => letter E (letters (o p)) r

theorem letter_factor (r : Row) : hFactors (letterAt o r) (allLetters o) := by
  standardize; intro _ _ e; exact congrFun e r

theorem passive_factor (f : Fuel) : hFactors (passive o f) (allLetters o) := by
  standardize; intro _ _ e; funext; beta_reduce; split
  · rfl
  · exact congrFun e _

theorem letters_uniform : hUniform (allLetters o) := by
  standardize; exact (((Uniform.equiv o).comp Uniform.snd).comp Uniform.snd).comp Uniform.fst

theorem letter_uniform (r : Row) : hUniform (letterAt o r) := by
  have h := letters_uniform o
  standardize with h
  exact h.comp (uniform_coordinate r)

theorem letter_indep {r s : Row} (h : r ≠ s) :
    hIndep (letterAt o r) (letterAt o s) := by
  have k := letters_uniform o
  standardize with h k
  exact cut_indep _ k (· = r)
    (fun _ _ e => e r rfl)
    (fun _ _ e => e s (Ne.symm h))

open Classical in
/-- The letters on active rows (after read permutation). -/
@[internal] def engaged (f : Fuel) : Packet E ⟶ᵢ Letters E :=
  ★[x:=allLetters o](fun p r => if ∃ t, f.Has r t then x p r else 0)

theorem engaged_indep (f) : hIndep (engaged o f) (passive o f) := by
  have k := letters_uniform o
  standardize with k
  apply cut_indep _ k (fun r => ∃ t, f.Has r t)
  · intro _ _ e; funext; beta_reduce
    split
    next g => exact e _ g
    next => rfl
  · intro _ _ e; funext; beta_reduce
    split
    next => rfl
    next g => exact e _ g

theorem engaged_factor (f) : hFactors (engaged o f) (allLetters o) := by
  standardize; intro _ _ e; funext; beta_reduce; split
  · exact congrFun e _
  · rfl

theorem engaged_pair_sep (f) :
    hSame (Leaf.joint (engaged o f) (passive o f)) (allLetters o) := by
  have k := engaged_factor o f; have l := passive_factor o f
  standardize with k l
  refine ⟨k.pair l,fun p q e => ?_⟩
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
  funext r
  by_cases h : ∃ t, f.Has r t
  · simpa only [h,ite_true] using congrFun e₁ r
  · simpa only [h,ite_false] using congrFun e₂ r

theorem engaged_iff (f) (p q : Packet E) :
    engaged o f p = engaged o f q ↔
      ∀ r, f.Uses r → letterAt o r p = letterAt o r q := by
  standardize
  constructor
  · intro e r h; simpa only [h,ite_true] using congrFun e r
  intro e
  funext r; beta_reduce; split
  next h => exact e r h
  next => rfl

theorem engaged_one (r t) :
    hSame (letterAt o r) (engaged o (.one r t)) := by
  simp only [hSame_iff,hFactors_iff,engaged_iff,Fuel.uses_one]
  exact ⟨fun _ _ e => e r rfl,fun _ _ e _ h => by subst h; exact e⟩

theorem joint_iff {P X Y : Obj.{0}} (x : P ⟶ᵢ X) (y : P ⟶ᵢ Y) (p q : P) :
    Leaf.joint x y p = Leaf.joint x y q ↔ x p = x q ∧ y p = y q := by
  standardize; simp

theorem engaged_pair (r t s u) :
    hSame (Leaf.joint (letterAt o r) (letterAt o s)) (engaged o (.pair r t s u)) := by
  simp only [hSame_iff,hFactors_iff,engaged_iff,Fuel.uses_pair,joint_iff]
  exact ⟨fun _ _ e => ⟨e r (.inl rfl),e s (.inr rfl)⟩,fun _ _ e _ h => by
    rcases h with rfl | rfl
    · exact e.1
    · exact e.2⟩

theorem engaged_eq {f g : Fuel} (h : ∀ r, f.Uses r ↔ g.Uses r) :
    engaged o f = engaged o g := by
  standardize with h
  classical
  funext p r; beta_reduce; exact if_congr (h r) rfl rfl

theorem passive_eq {f g : Fuel} (h : ∀ r, f.Uses r ↔ g.Uses r) :
    passive o f = passive o g := by
  standardize with h
  classical
  funext p r; beta_reduce; exact if_congr (h r) rfl rfl

end OAI.NumberTheory.RankCircuits.Ramp.Bands
