module

public import OAI.NumberTheory.Transcendence.Schanuel.Osculation.PathTests
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Integer relations among path tests

Following §M3 of the Schanuel manuscript, describe the tests by a split integer matrix.
Each additional test can require an integer combination of the variables to vanish.
Finitely many such tests enforce all integer relations.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Osculation

open PowerSeries Matrix

variable {K : IntermediateField ℚ ℂ} {I α : Type} [Fintype I]

structure IntegralDiagram (m : ℕ) (H : α → Matrix I I K⟦X⟧) (deg : I → ℕ)
    (e : I → K⟦X⟧) (target : (I → ℂ) → Prop) where
  Var : Type
  Slot : Type
  [ftVar : Fintype Var]
  [ftSlot : Fintype Slot]
  [decVar : DecidableEq Var]
  [decSlot : DecidableEq Slot]
  mark : Var
  M : Matrix (Slot × (Fin (m+1) → Bool)) Var ℤ
  split : ∀ j, ∃ t, ∀ k, M t k = if k = j then 1 else 0
  screen : Slot → PathTest K I α m
  good : ∀ s, (screen s).good H deg
  high : ∃ v : Var → I → K⟦X⟧, v mark = e ∧ ∀ s u, ∑ j, M (s,u) j • v j = (screen s).input u
  low : ∀ w : Var → I → ℂ⟦X⟧, (∀ s, (screen s).accept H deg (fun u => ∑ j, M (s,u) j • w j)) →
    target (constant (w mark))

attribute [instance] IntegralDiagram.ftVar IntegralDiagram.ftSlot IntegralDiagram.decVar IntegralDiagram.decSlot

variable {m : ℕ} {H : α → Matrix I I K⟦X⟧} {deg : I → ℕ} {e : I → K⟦X⟧}
    {target : (I → ℂ) → Prop}

namespace IntegralDiagram

variable (D : IntegralDiagram m H deg e target)

instance : Nonempty D.Var := ⟨D.mark⟩

instance : Nonempty D.Slot :=
  (D.split D.mark).elim fun t _ => ⟨t.1⟩

lemma split_matrix : ∃ L : Matrix _ _ ℤ, L * D.M = (1 : Matrix D.Var D.Var ℤ) := by
  choose t ht using D.split
  refine ⟨of fun i j => if j = t i then 1 else 0, ?_⟩
  ext i k
  simp [mul_apply, ht, Matrix.one_apply,eq_comm]

lemma high_lift : ∃ v : D.Var → I → ℂ⟦X⟧, v D.mark = Osculation.lift ∘ e ∧
    ∀ s u, ∑ j, D.M (s,u) j • v j = Osculation.lift ∘ (D.screen s).input u := by
  obtain ⟨v,start,h⟩ := D.high
  refine ⟨fun j => Osculation.lift ∘ v j, by simp only [start], fun s u => ?_⟩
  rw [← h]
  funext i
  simp

end IntegralDiagram

private lemma match_rows {J A B : Type} [Fintype J]
    [AddCommGroup A] [AddCommGroup B] [Module ℚ A] [Module ℚ B]
    (v : J → A) (w : J → B)
    (compat : (Fintype.linearCombination ℤ v).ker ≤ (Fintype.linearCombination ℤ w).ker) :
    ∃ T : A →ₗ[ℚ] B, ∀ j, T (v j) = w j := by
  classical
  have : Module.Injective ℤ B := by
    let : DivisibleBy B ℤ := ⟨fun b n => (n:ℚ)⁻¹ • b, by simp, fun {n} b h => by
      simpa only [Int.cast_smul_eq_zsmul] using
        smul_inv_smul₀ ((Int.cast_ne_zero (α := ℚ)).mpr h) b⟩
    exact (Module.Baer.of_divisible _).injective
  let f := Fintype.linearCombination ℤ v
  obtain ⟨L,hL⟩ := Module.Injective.out
    (f.range.subtype.comp f.quotKerEquivRange.toLinearMap)
    (Subtype.val_injective.comp f.quotKerEquivRange.injective)
    (f.ker.liftQ (Fintype.linearCombination ℤ w) compat)
  refine ⟨⟨L.toAddHom, map_rat_smul L⟩, fun j => ?_⟩
  let z (k : J) : ℤ := if k = j then 1 else 0
  have h : L (Fintype.linearCombination ℤ v z) = Fintype.linearCombination ℤ w z :=
    hL (f.ker.mkQ z)
  change L (v j) = _
  simpa [Fintype.linearCombination_apply,z,ite_smul] using h

private theorem exists_integralDiagram {S : Type} [Fintype S]
    (screen : S → PathTest K I α m)
    (good : ∀ s, (screen s).good H deg)
    (s₀ : S) (init : (screen s₀).v = e)
    (force : ∀ T : Operator K I, (∀ s, (screen s).pass H deg T) →
      target (constant (T e))) :
    Nonempty (IntegralDiagram m H deg e target) := by
  classical
  let J := S × (Fin (m+1) → Bool)
  let v (j : J) := (screen j.1).input j.2
  have base : v (s₀, fun _ => false) = e := (PathTest.input_false _).trans init
  obtain ⟨R,rel⟩ := IsNoetherian.noetherian (Fintype.linearCombination ℤ v).ker
  refine ⟨{
    Var := J
    Slot := S ⊕ R
    mark := (s₀,fun _ => false)
    M := of fun t k => Sum.elim
      (fun s => if k = (s,t.2) then 1 else 0)
      (fun r : R => if t.2 = (fun _ => true) then r.val k else 0)
      t.1
    split := fun (s,u) => ⟨(.inl s,u), fun _ => rfl⟩
    screen := Sum.elim screen (fun _ => ⟨0,0,none⟩)
    good := Sum.rec good (fun _ _ => by simp)
    high := ⟨v,base,?_⟩
    low := ?_ }⟩
  · rintro (s|r) u
    · simp [ite_smul,v,J]
    have h : ∑ j, r.val j • v j = 0 :=
      show r.val ∈ (Fintype.linearCombination ℤ v).ker from rel ▸ Submodule.subset_span r.property
    by_cases hu : u = (fun _ => true)
    · simpa [hu, PathTest.input,cubeInput] using h
    · simp [hu,PathTest.input,cubeInput]
  · intro w accept
    have compat : (Fintype.linearCombination ℤ v).ker ≤ (Fintype.linearCombination ℤ w).ker := by
      rw [← rel, Submodule.span_le]
      intro r hr
      show ∑ j, r j • w j = 0
      have h := accept (.inr ⟨r,hr⟩)
      simp only [Sum.elim_inr,PathTest.accept,of_apply] at h
      rw [Finset.sum_eq_single (fun _ => true)] at h
      · simpa [cubeRow] using h
      · intro u _ ne; simp [ne]
      · simp
    obtain ⟨T,hT⟩ := match_rows v w compat
    rw [← hT,base]
    apply force
    intro s
    have eq : T ∘ (screen s).input = fun u => w (s,u) :=
      funext fun u => hT (s,u)
    rw [PathTest.pass, eq]
    simpa [ite_smul,J] using accept (.inl s)

theorem FiniteTests.exists_diagram (h : FiniteTests m H deg e target) :
    Nonempty (IntegralDiagram m H deg e target) := by
  obtain ⟨F,good,force⟩ := h
  classical
  let screen : Option F → PathTest K I α m
    | some s => s.val
    | none => ⟨e,0,none⟩
  refine exists_integralDiagram screen ?_ none rfl (fun T pass => force T (fun s hs => pass (some ⟨s,hs⟩)))
  rintro (_|⟨s⟩)
  · simp [PathTest.good,screen]
  · exact good s.val s.property

end OAI.NumberTheory.Transcendence.Schanuel.Osculation
