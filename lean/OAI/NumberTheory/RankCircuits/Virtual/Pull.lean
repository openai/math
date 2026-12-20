module

public import OAI.NumberTheory.RankCircuits.Virtual.Acquire

/-!
# Pullback of signals and tapes along surjections
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip
variable {K α β γ : Type} [Field K] {v : K →+* L} {z w : Sig S L α}
  {t u : Tape S L α} {f : β → α} {g : γ → β}

def copy (f : β → α) (t : Tape S L α) : Tape S L β := t.map (Extra.pull f)

lemma used_mono (h : t ≤ u) : used t ⊆ used u :=
  iUnion_mono fun _ => iUnion_mono' fun hx => ⟨Multiset.mem_of_le h hx,subset_rfl⟩

lemma used_fin (t : Tape S L α) : (used t).Finite :=
  (t.finite_toSet).biUnion fun e _ => by
    cases e with
    | tap z => exact z.vars.finite_toSet
    | split r z => exact z.vars.finite_toSet.insert _

lemma sig_id (z : Sig S L α) : signalPull id z = z := MvPolynomial.map_id z

lemma sig_comp (f : β → α) (g : γ → β) (z : Sig S L α) :
    signalPull g (signalPull f z) = signalPull (f ∘ g) z := by
  rw [signalPull,signalPull,MvPolynomial.map_map]
  rfl

lemma sig_vars (hf : Function.Surjective f) (z : Sig S L α) : vars (signalPull f z) = vars z := by
  rw [vars,vars,signalPull,MvPolynomial.vars_map_of_injective]
  intro a b h
  exact funext fun i => by obtain ⟨j,rfl⟩ := hf i; exact congrFun h j

lemma sig_leaf (f : β → α) (a : α → L) :
    signalPull f (ofFun a : Sig S L α) = ofFun (a ∘ f) := MvPolynomial.map_C _ _

lemma sig_var (f : β → α) (r : Row S L) :
    signalPull f (variableAt r : Sig S L α) = variableAt r := MvPolynomial.map_X _ _

lemma copy_id (t : Tape S L α) : copy id t = t := by
  unfold copy
  rw [show Extra.pull (S:=S) (R:=Row S L) (L:=L) (id : α → α) = id from
    funext fun e => by cases e <;> simp [Extra.pull,sig_id], Multiset.map_id]

lemma copy_comp (f : β → α) (g : γ → β) (t : Tape S L α) :
    copy g (copy f t) = copy (f ∘ g) t := by
  unfold copy
  rw [Multiset.map_map]
  congr 1
  funext e
  cases e <;> simp [Extra.pull,sig_comp]

lemma copy_mono (f : β → α) (h : t ≤ u) : copy f t ≤ copy f u := Multiset.map_le_map h

lemma copy_zero (f : β → α) : copy f (0 : Tape S L α) = 0 := by simp [copy]

lemma copy_add (f : β → α) (t u : Tape S L α) :
    copy f (t+u) = copy f t + copy f u := by simp [copy]

lemma copy_single (f : β → α) (e : Extra S (Row S L) L α) :
    copy f {e} = {e.pull f} := by simp [copy]

lemma used_copy (hf : Function.Surjective f) (t : Tape S L α) : used (copy f t) = used t := by
  have eq (e : Extra S (Row S L) L α) : (e.pull f).vars = e.vars := by
    cases e <;> simp [Extra.pull,Extra.vars,sig_vars hf]
  ext r; simp [used,copy,eq]

lemma physical_zero : Physical (0 : Tape S L α) := by simp [Physical,used_zero]

lemma Physical.copy (p : Physical t) (hf : Function.Surjective f) : Physical (copy f t) := by
  rwa [Physical,used_copy hf]

lemma Physical.add (p : Physical t) (q : Physical u) : Physical (t+u) := by
  rw [Physical,used_add]
  exact union_subset p q

def World.after (W : World S v α) (p : Physical t) : World S v α :=
  ⟨⟨W.c,W.good,W.tape+t,W.physical.add p⟩,W.eng⟩

def Own (t : Tape S L α) (z : Sig S L α) := vars z ⊆ used t

lemma Own.mono (o : Own t z) (h : t ≤ u) : Own u z := Subset.trans o (used_mono h)

lemma Own.copy (o : Own t z) (hf : Function.Surjective f) : Own (copy f t) (signalPull f z) := by
  rwa [Own,sig_vars hf,used_copy hf]

lemma Own.sub (o : Own t z) (p : Own t w) : Own t (z-w) := vars_sub o p
lemma Own.mul (o : Own t z) (p : Own t w) : Own t (z*w) := vars_mul o p
lemma Own.add (o : Own t z) (p : Own t w) : Own t (z+w) :=
  fun _ hr => union_subset o p (Finset.mem_union.mp (MvPolynomial.vars_add_subset z w hr))

def Apart (t : Tape S L α) (u : Tape S L β) := Disjoint (used t) (used u)

lemma Apart.symm {w : Tape S L β} (h : Apart t w) : Apart w t := Disjoint.symm h

lemma apart_add {w : Tape S L β} : Apart w (t+u) ↔ Apart w t ∧ Apart w u := by
  simp [Apart,used_add]

lemma apart_zero (t : Tape S L α) : Apart t (0 : Tape S L β) := by simp [Apart,used_zero]

end OAI.NumberTheory.RankCircuits.Virtual
