module

public import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.BiproConcrete

/-!
# Length on finite biproducts
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Length

variable {C : Ac} [Abel C] {G : Type*} [AddCommMonoid G] [PartialOrder G]
  (ℓ : Length C G)
  {ι : Type*} [Fintype ι] {X Y : ι → C}

theorem sb_prodPi (S : ∀ i, Sb (X i)) :
    ℓ.sb (Sb.prodPi S) = ∑ i, ℓ.sb (S i) := by
  classical
  let U (s : Finset ι) := Sb.prodPi fun i => if i ∈ s then S i else ⊥
  have aux (s : Finset ι) : ℓ.sb (U s) = ∑ i ∈ s, ℓ.sb (S i) := by
    induction s using Finset.induction_on with
    | empty => simp [U]
    | @insert i s hi ih =>
      let p := bipro.proj X i
      have h : U (insert i s) ⊓ p.ker = U s := by
        apply Sb.ext
        intro x
        constructor
        · rintro ⟨ha, hb⟩ j
          by_cases hj : j = i
          · subst j
            simp only [ite_eq_right hi]
            exact hb
          · simpa [hj] using ha j
        · intro ha
          have h0 : p x = 0 := by simpa [hi] using ha i
          refine ⟨fun j => ?_, h0⟩
          by_cases hj : j = i
          · subst j
            rw [show bipro.proj X i x = 0 from h0]
            exact Sb.zero_mem _
          · simpa [hj] using ha j
      have hp : p.push (U (insert i s)) = S i := by simp [U,p]
      rw [← sb_push_add _ p, hp, h, ih, Finset.sum_insert hi]
  simpa [U] using aux Finset.univ

theorem apply_bipro (X : ι → C) : ℓ (bipro X) = ∑ i, ℓ (X i) := by
  simpa using ℓ.sb_prodPi (X := X) (fun _ => ⊤)

theorem rk_bipro_map (f : ∀ i, Mor (X i) (Y i)) :
    ℓ.rk (bipro.map f) = ∑ i, ℓ.rk (f i) := by
  rw [rk, bipro.range_map, sb_prodPi]
  rfl

end OAI.NumberTheory.Langlands.Length
