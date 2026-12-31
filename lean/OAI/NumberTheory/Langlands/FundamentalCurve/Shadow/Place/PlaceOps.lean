module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Place

/-! Extending finite placements, and placing rows in large fibers. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Place

section Finite
variable {I T : Type*} {a : I → T}

theorem exists_swap {x y : I} (h : a x = a y) :
    ∃ e : (Place a a)ˣ, e.val x = y ∧ ∀ i, i ≠ x → i ≠ y → e.val i = i := by
  classical
  let p : Place a a :=
    ⟨(Equiv.swap x y).toEmbedding, by
      intro i
      change a (Equiv.swap x y i) = _
      rw [Equiv.swap_apply_def]
      split_ifs with hx hy
      · exact h.symm.trans (congrArg a hx).symm
      · exact h.trans (congrArg a hy).symm
      · rfl⟩
  have hp : p * p = 1 := ext fun i =>
    congrArg (fun f : Equiv.Perm I => f i) (Equiv.swap_swap x y)
  refine ⟨⟨p,p,hp,hp⟩, Equiv.swap_apply_left _ _, fun i hix hiy => ?_⟩
  change Equiv.swap x y i = i
  simp only [Equiv.swap_apply_def, ite_eq_right hix, ite_eq_right hiy]

/-- Extend a finite partial injection to a label-preserving permutation. -/
theorem exists_unit (a : I → T) (s : Finset I) (f : I → I)
    (inj : Set.InjOn f s) (lab : ∀ i ∈ s, a (f i) = a i) :
    ∃ e : (Place a a)ˣ, ∀ i ∈ s, e.val i = f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨e, he⟩ := ih (inj.mono (fun _ hi => Finset.mem_insert_of_mem hi))
      (fun _ hi => lab _ (Finset.mem_insert_of_mem hi))
    have hx' := Finset.mem_insert_self x s
    obtain ⟨g,hg,hfix⟩ := exists_swap ((e.val.label x).trans (lab _ hx').symm)
    refine ⟨g * e, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl|hi'
    · exact hg
    · have hix : i ≠ x := fun h => hx (h ▸ hi')
      refine (hfix _ (e.val.injective.ne hix) ?_).trans (he i hi')
      rw [he i hi']
      exact fun h => hix (inj hi hx' h)

/-- Approximate any injection on finite sets by permutations. -/
theorem approximate (p : Place a a) (s : Finset I) :
    ∃ e : (Place a a)ˣ, ∀ i ∈ s, e.val i = p i :=
  exists_unit a s p p.injective.injOn (fun i _ => p.label i)

end Finite

open Cardinal
universe u
variable {I J : Type u} {T : Type*}

/-- If each target fiber is large, there is a label-preserving injection. -/
theorem nonempty_of_large (a : I → T) (b : J → T)
    (h : ∀ t, #I ≤ #{j | b j = t}) : Nonempty (Place a b) := by
  let f (t) := ((le_def _ _).mp (h t)).some
  let g (i : I) := (f (a i) i).val
  have lab i : b (g i) = a i := (f (a i) i).property
  refine ⟨⟨⟨g,?_⟩, lab⟩⟩
  intro i i' he
  have ha : a i = a i' := by rw [← lab, he, lab]
  unfold g at he
  rw [ha] at he
  exact (f (a i')).injective (Subtype.ext he)

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Place
