module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Price
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Selector
public import OAI.NumberTheory.Langlands.Noise.API
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Thermal subregister splitting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics

open ArithmeticGeometry.Langlands

section

open EN Lab

variable {G : Geo finiteKit} {A B C : Alphabet}

theorem SplitOff.trans {p : Port A B} {q : Port B C}
    {x : State G A} {y : State G B} {z : State G C}
    (hp : SplitOff p x y) (hq : SplitOff q y z) :
    SplitOff (p.trans q) x z := by
  obtain ⟨D, u, g, rfl, rfl⟩ := hp
  obtain ⟨E, v, h, rfl, rfl⟩ := hq
  exact ⟨D.prod E, u ⊗ₑ v,
    (Gate.assoc A D E).symm.trans ((g.prod (.refl E)).trans h), rfl, by
      rw [push_trans, push_trans, push_assoc_symm, push_prod, push_refl]⟩

theorem SplitOff.gate (g : A.Gate B) (x : State G A) :
    SplitOff g.port x (push g x) :=
  ⟨_, 0, (Gate.prodUnit A).trans g, rfl, by rw [push_trans, push_prodUnit]⟩

theorem SplitOff.gate_symm (g : A.Gate B) (x : State G A) :
    SplitOff g.symm.port (push g x) x := by
  simpa only [push_symm_push] using SplitOff.gate g.symm (push g x)

theorem SplitOff.refl (x : State G A) : SplitOff (.refl A) x x := by
  simpa only [push_refl, Port.port_refl] using SplitOff.gate (.refl A) x

theorem SplitOff.left (x : State G A) (y : State G B) :
    SplitOff (.left A B) x (x ⊗ₑ y) :=
  ⟨B, y, .refl _, rfl, push_refl _⟩

theorem SplitOff.right (x : State G A) (y : State G B) :
    SplitOff (.right A B) y (x ⊗ₑ y) :=
  ⟨A, x, .swap B A, rfl, push_swap y x⟩

theorem SplitOff.prod {D : Alphabet} {p : Port A C} {q : Port B D}
    {x : State G A} {y : State G B} {z : State G C} {t : State G D}
    (hp : SplitOff p x z) (hq : SplitOff q y t) :
    SplitOff (p.prod q) (x ⊗ₑ y) (z ⊗ₑ t) := by
  obtain ⟨E, u, g, rfl, rfl⟩ := hp
  obtain ⟨F, v, h, rfl, rfl⟩ := hq
  exact ⟨E.prod F, u ⊗ₑ v, (Gate.shuffle _ _ _ _).trans (g.prod h),
    rfl, by rw [push_trans, push_shuffle, push_prod]⟩

end

open EN Noise Probability.Langlands.Cov

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {S : Setup E K} {k D : ℕ} {P : Palette S k D} {G : Geo finiteKit}
  (hP : P.Exact) (hG : Physical G)
  {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]

include hP hG in
/-- Independent block profile for any selected block. -/
theorem SplitOff.profile_select (l : ν → ℕ) (e : ι ↪ ν)
    (f : ι ⊕ κ ≃ ν) (hf : ∀ i, f (.inl i) = e i)
    (Q : Point ι) (R : Point κ) :
    SplitOff (wireSelect (Word K k) e) (P.profile G (l ∘ e) Q)
      (P.profile G l ((Q.prod R).reindex f)) := by
  let r := l ∘ f ∘ Sum.inr
  refine ⟨_, P.profile G r R, sumGate.symm.trans (reindexGate f), ?_, ?_⟩
  · apply Port.ext
    intro x a
    funext i
    obtain ⟨i | i, rfl⟩ := f.surjective i
    · simp [sumGate_apply, wireSelect]
      rw [hf, Port.put_select]
      rfl
    · have hn : f (.inr i) ∉ Set.range e := by
        rintro ⟨j, hj⟩
        rw [← hf] at hj
        cases f.injective hj
      simp [sumGate_apply, wireSelect, hn]
      rfl
  · rw [push_trans, ← hP.prod hG, push_symm_push, hP.reindex hG]
    have : Sum.elim (l ∘ e) r = l ∘ f := by
      ext (i | i)
      · simp [hf]
      · rfl
    rw [this, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

include hP hG in
theorem SplitOff.profile_diag [DecidableEq ν] [DecidableEq ι]
    (l : ν → ℕ) (e : ι ↪ ν) (t : ν → ℝ) :
    SplitOff (wireSelect (Word K k) e) (P.profile G (l ∘ e) (diag (t ∘ e)))
      (P.profile G l (diag t)) := by
  classical
  let κ := {i // i ∉ Set.range e}
  let f : ι ⊕ κ ≃ ν := (Equiv.sumCongr (Equiv.ofInjective e e.injective)
    (Equiv.refl κ)).trans (Equiv.sumCompl (· ∈ Set.range e))
  have hf : ∀ i, f (.inl i) = e i := fun _ ↦ rfl
  have : diag t = ((diag (t ∘ e)).prod (diag (t ∘ f ∘ Sum.inr))).reindex f := by
    ext i j : 2
    obtain ⟨i | i, rfl⟩ := f.surjective i <;>
      obtain ⟨j | j, rfl⟩ := f.surjective j <;>
      simp [Matrix.diagonal_apply, Matrix.reindex_apply]
    rw [hf]
  rw [this]
  exact SplitOff.profile_select hP hG l e f hf _ _

include hP hG in
theorem SplitOff.profile_axis [DecidableEq ι]
    (l : ι → ℕ) (t : ι → ℝ) (i : ι) :
    SplitOff (wireCoord (Word K k) i) (P.scalar G (l i) (t i))
      (P.profile G l (diag t)) := by
  let e : Unit ↪ ι := ⟨fun _ ↦ i, fun _ _ _ ↦ rfl⟩
  have : wireCoord (Word K k) i = singleGate.symm.port.trans (wireSelect (Word K k) e) := by
    have : (singleGate (α := Word K k)).symm.port = wireCoord (Word K k) () := by
      ext
      simp [wireCoord]
    rw [this, wireCoord, wireCoord, wireSelect, Port.coord_select_const]
    rfl
  rw [this]
  exact (SplitOff.gate_symm singleGate _).trans (SplitOff.profile_diag hP hG l e t)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics
