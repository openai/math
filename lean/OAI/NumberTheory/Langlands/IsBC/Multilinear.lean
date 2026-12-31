module

public import OAI.NumberTheory.Langlands.IsBC.AlgebraBasic
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Multilinear maps: extension through base change
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.IsBC

open Function

variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
variable {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  [AddCommGroup P] [Module S P] {f : M →ₛₗ[σ] N}
variable {ι : Type}

section Induction

variable [DecidableEq ι]

/-- Base change induction in a finite subset of the coordinates. -/
lemma tupleInduction (hf : IsBC f) {D : (ι → N) → Prop} (v : ι → N) (s : Finset ι)
    (pure : ∀ w : ι → N, (∀ i ∈ s, w i ∈ Set.range f) →
      (∀ i ∉ s, w i = v i) → D w)
    (add : ∀ i ∈ s, ∀ w a b, D (update w i a) → D (update w i b) → D (update w i (a+b)))
    (smul : ∀ i ∈ s, ∀ w (c : S) a, D (update w i a) → D (update w i (c • a))) :
    D v := by
  induction s using Finset.induction_on generalizing v with
  | empty => exact pure v (by simp) (by simp)
  | @insert i s hi ih =>
    suffices ∀ a, D (update v i a) from by simpa using this (v i)
    intro a
    refine hf.inductionOn a ?_ (add i (by simp) v) (smul i (by simp) v)
    intro m
    apply ih _ _ (fun j hj => add j (by simp [hj])) (fun j hj => smul j (by simp [hj]))
    intro w hw hw'
    apply pure
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hw' _ hi, update_self]; exact ⟨_, rfl⟩
      · exact hw j hj
    · intro j hj
      simp only [Finset.mem_insert, not_or] at hj
      rw [hw' _ hj.2, update_of_ne hj.1]

@[elab_as_elim]
lemma tupleInductionOn [Finite ι] (hf : IsBC f) {D : (ι → N) → Prop} (v : ι → N)
    (pure : ∀ w : ι → M, D (f ∘ w))
    (add : ∀ i w a b, D (update w i a) → D (update w i b) → D (update w i (a+b)))
    (smul : ∀ i w (c : S) a, D (update w i a) → D (update w i (c • a))) :
    D v := by
  let := Fintype.ofFinite ι
  refine hf.tupleInduction v Finset.univ ?_ (fun i _ => add i) (fun i _ => smul i)
  intro w hw _
  choose m hm using fun i => hw i (Finset.mem_univ i)
  rw [← show f ∘ m = w from funext hm]
  exact pure m

end Induction

lemma mlExt [Finite ι] (hf : IsBC f) {g h : MultilinearMap S (fun _ : ι => N) P}
    (e : ∀ w : ι → M, g (f ∘ w) = h (f ∘ w)) : g = h := by
  classical
  ext v
  refine hf.tupleInductionOn v e ?_ ?_
  · intro i w a b ha hb
    rw [g.map_update_add, h.map_update_add, ha, hb]
  · intro i w c a ha
    rw [g.map_update_smul, h.map_update_smul, ha]

/-- Extend a multilinear map in all variables. -/
lemma mlLift [Module R P] (hf : IsBC f) (rsmul : ∀ (r : R) (p : P), r • p = σ r • p)
    {n : ℕ} (g : MultilinearMap R (fun _ : Fin n => M) P) :
    ∃ g' : MultilinearMap S (fun _ : Fin n => N) P, ∀ w, g' (f ∘ w) = g w := by
  induction n with
  | zero =>
    exact ⟨⟨fun _ => g 0, by intros _ _ i; exact Fin.elim0 i,
      by intros _ _ i; exact Fin.elim0 i⟩, fun _ => congrArg g (Subsingleton.elim ..)⟩
  | succ n ih =>
    choose l hl using fun m => ih (g.curryLeft m)
    let l' : M →ₛₗ[σ] MultilinearMap S (fun _ : Fin n => N) P :=
      { toFun := l
        map_add' := fun a b => hf.mlExt fun w => by
          rw [hl, map_add]
          simp only [add_apply, hl]
        map_smul' := fun r a => hf.mlExt fun w => by
          rw [hl, map_smul]
          simp only [smul_apply, hl, rsmul] }
    refine ⟨(hf.lift l').uncurryLeft, fun w => ?_⟩
    change hf.lift l' (f (w 0)) (f ∘ Fin.tail w) = _
    rw [lift_apply]
    change l _ _ = _
    rw [hl, MultilinearMap.curryLeft_apply, Fin.cons_self_tail]

end OAI.NumberTheory.Langlands.IsBC
end

/-!
# Alternating maps: extension through base change
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.IsBC

open Function

variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
variable {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  [AddCommGroup P] [Module S P] {f : M →ₛₗ[σ] N}

lemma altLift [Module R P] (hf : IsBC f) (rsmul : ∀ (r : R) (p : P), r • p = σ r • p)
    {n : ℕ} (g : M [⋀^Fin n]→ₗ[R] P) :
    ∃ g' : N [⋀^Fin n]→ₗ[S] P, ∀ w, g' (f ∘ w) = g w := by
  obtain ⟨h, hh⟩ := hf.mlLift rsmul g.toMultilinearMap
  change ∀ w, h (f ∘ w) = g w at hh
  refine ⟨⟨h, ?_⟩, hh⟩
  intro v i j hv hij
  have skew : h.domDomCongr (Equiv.swap i j) = -h := by
    apply hf.mlExt
    intro w
    change h (f ∘ w ∘ _) = -h (f ∘ w)
    rw [hh, hh, g.map_swap _ hij]
  suffices ∀ a, h (update (update v i a) j a) = 0 from by
    have := this (v i)
    rwa [update_eq_self, hv, update_eq_self] at this
  intro a
  induction a using hf.inductionOn with
  | mem m =>
    apply hf.tupleInduction (D := fun w => h w = 0) _ ((Finset.univ.erase i).erase j)
    · intro w hw hw'
      have lift : ∀ k, ∃ b, f b = w k ∧ ((k = i ∨ k = j) → b = m) := by
        intro k
        by_cases hi : k = i
        · subst k
          exact ⟨m, by rw [hw' i (by simp), update_of_ne hij, update_self], fun _ => rfl⟩
        by_cases hj : k = j
        · subst k
          exact ⟨m, by rw [hw' j (by simp), update_self], fun _ => rfl⟩
        obtain ⟨b,r⟩ := hw k (by simp [hi,hj])
        exact ⟨b,r,by simp [hi,hj]⟩
      choose u hu hu' using lift
      rw [← show f ∘ u = w from funext hu, hh]
      exact g.map_eq_zero_of_eq u (by rw [hu' i (.inl rfl), hu' j (.inr rfl)]) hij
    · intro _ _ _ _ _ ha hb; rw [h.map_update_add, ha, hb, add_zero]
    · intro _ _ _ _ _ ha; rw [h.map_update_smul, ha, smul_zero]
  | add a b ha hb =>
    rw [h.map_update_add, update_comm hij, update_comm hij,
      h.map_update_add, h.map_update_add, ← update_comm hij a a v, ← update_comm hij b b v,
      ha, hb, zero_add, add_zero]
    have e := DFunLike.congr_fun skew (update (update v j b) i a)
    change h ((update (update v j b) i a) ∘ _) = -_ at e
    apply eq_neg_iff_add_eq_zero.mp
    rw [← e]
    congr 1
    funext k
    by_cases hi : k = i
    · simp [hi, hij.symm]
    by_cases hj : k = j
    · simp [hj, hij.symm]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]
  | smul c a ha =>
    rw [h.map_update_smul, update_comm hij, h.map_update_smul, ← update_comm hij,
      ha, smul_zero, smul_zero]

end OAI.NumberTheory.Langlands.IsBC
end
