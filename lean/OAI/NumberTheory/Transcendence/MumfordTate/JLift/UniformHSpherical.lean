module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformHField
import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformHGenerators

/-!
# Orthogonal generators over a spherically complete field

For a function field as in `Generators`, multiplicative generation by
a finite-dimensional system combines with spherical completeness of the
constant field to give generation from a finite set using multiplication,
division and *noncancelling* joins.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H

open Polynomial

variable {Ω Γ : Type} [Field Ω] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation Ω Γ} {K L : Subfield Ω}

/-- Spherical completeness in ball solvability form. -/
def Spherical (v : Valuation Ω Γ) (S : Set Ω) : Prop :=
  ∀ {ι : Type} (c : ι → Ω) (r : ι → Γ), (∀ i, c i ∈ S) →
    (∀ i j, v (c i - c j) ≤ max (r i) (r j)) →
    ∃ y ∈ S, ∀ i, v (y - c i) ≤ r i

lemma Spherical.best {S : Set Ω} (h : Spherical v S) (f : Ω) :
    ∃ y ∈ S, ∀ z ∈ S, v (f - y) ≤ v (f - z) := by
  obtain ⟨y,hy,he⟩ := h Subtype.val (fun z : S => v (f-z)) Subtype.property (by
    intro i j
    convert v.map_sub (f-j) (f-i) using 1
    · congr 1; abel
    · exact max_comm ..)
  refine ⟨y,hy,fun z hz => ?_⟩
  rw [show f-y = (f-z) - (y-z) by abel]
  exact (v.map_sub ..).trans (max_le le_rfl (he ⟨z,hz⟩))

/-- A system closed under multiplication, inversion, noncancelling sums. -/
structure ClosedOps (v : Valuation Ω Γ) (K : Subfield Ω) (P : Ω → Prop) : Prop where
  const (a : Ω) (ha : a ∈ K) : P a
  mul {a b : Ω} (ha : P a) (hb : P b) : P (a*b)
  inv {a : Ω} (ha : P a) : P a⁻¹
  add {a b : Ω} (ha : P a) (hb : P b) (h : v (a+b) = max (v a) (v b)) : P (a+b)

structure Frame (v : Valuation Ω Γ) (K : Subfield Ω) (S : Set Ω) where
  elt : Set Ω
  finite : elt.Finite
  sub : elt ⊆ S
  lift (P : Ω → Prop) : ClosedOps v K P → (∀ x ∈ elt, P x) → ∀ x ∈ S, P x

open Submodule

private lemma split_line {W : Submodule K Ω} (h : Spherical v W)
    (f : Ω) :
    ∃ e : Ω, W ⊔ K ∙ f = W ⊔ K ∙ e ∧
      ∀ y ∈ W, ∀ c : K, v (y + c • e) = max (v y) (v (c • e)) := by
  obtain ⟨b,hb,hbest⟩ := h.best f
  refine ⟨f-b, ?_, fun y hy c => ?_⟩
  · apply le_antisymm <;>
      refine sup_le le_sup_left ((span_singleton_le_iff_mem ..).mpr (mem_sup.mpr ?_))
    · exact ⟨_, hb, _, mem_span_singleton_self _, by abel⟩
    · exact ⟨_, W.neg_mem hb, _, mem_span_singleton_self _, by abel⟩
  by_cases hc : c = 0
  · simp [hc]
  have he : v (c • (f-b)) ≤ v (y + c • (f-b)) := by
    rw [← smul_inv_smul₀ hc y, ← smul_add, add_comm, sub_add_eq_add_sub, ← sub_sub_eq_add_sub]
    rw [Algebra.smul_def, Algebra.smul_def c, map_mul, map_mul]
    exact mul_le_mul_right (hbest _ (W.sub_mem hb (W.smul_mem _ hy))) _
  apply le_antisymm (v.map_add ..)
  refine max_le ?_ he
  simpa using (v.map_sub (y + c • (f-b)) (c • (f-b))).trans (max_le le_rfl he)

private lemma sphere_line (h : Spherical v K) (e : Ω) : Spherical v (K ∙ e : Submodule K Ω) := by
  intro ι c r hc he
  choose a ha using fun i => mem_span_singleton.mp (hc i)
  by_cases hz : e = 0
  · exact ⟨0,zero_mem _,fun i => by simp [← ha i, hz]⟩
  have hp := pos_iff_ne_zero.mpr ((map_ne_zero v).mpr hz)
  change ∀ i, (a i : Ω) * e = c i at ha
  obtain ⟨b,hb,hb'⟩ := h _ (fun i => r i / v e) (fun i => (a i).property) (by
    intro i j
    rw [le_max_iff, le_div_iff₀ hp, le_div_iff₀ hp, ← le_max_iff, ← map_mul, sub_mul, ha, ha]
    exact he i j)
  refine ⟨b * e, mem_span_singleton.mpr ⟨⟨b,hb⟩, rfl⟩, fun i => ?_⟩
  rw [← ha, ← sub_mul, map_mul]
  exact (le_div_iff₀ hp).mp (hb' i)

private lemma sup_step {U V : Submodule K Ω}
    (orth : ∀ a ∈ U, ∀ b ∈ V, v (a+b) = max (v a) (v b))
    (hU : Spherical v U) (hV : Spherical v V) :
    Spherical v ↑(U ⊔ V : Submodule K Ω) := by
  intro ι c r hc he
  choose a ha b hb e using fun i => mem_sup.mp (hc i)
  have h (i j) := he i j
  simp only [← e, add_sub_add_comm, orth _ (U.sub_mem (ha _) (ha _)) _
    (V.sub_mem (hb _) (hb _)), max_le_iff] at h
  obtain ⟨y,hy,hy'⟩ := hU a r ha fun i j => (h i j).1
  obtain ⟨z,hz,hz'⟩ := hV b r hb fun i j => (h i j).2
  refine ⟨y+z,mem_sup.mpr ⟨_,hy,_,hz,rfl⟩,fun i => ?_⟩
  rw [← e, add_sub_add_comm]
  exact (v.map_add ..).trans (max_le (hy' i) (hz' i))

lemma Spherical.frame_submodule (h : Spherical v K)
    (W : Submodule K Ω) (hW : W.FG) :
    Spherical v W ∧ Nonempty (Frame v K W) := by
  obtain ⟨s,hs,rfl⟩ := fg_def.mp hW
  clear hW
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    rw [span_empty]
    exact ⟨by rw [← span_zero_singleton]; exact sphere_line h 0,
      ⟨∅, Set.finite_empty, Set.empty_subset _, fun _ hP _ x hx =>
        mem_bot _ |>.mp hx ▸ hP.const 0 (zero_mem _)⟩⟩
  | @insert f s _ _ ih =>
    obtain ⟨hw,⟨F⟩⟩ := ih
    obtain ⟨e,he,ho⟩ := split_line hw f
    rw [span_insert, sup_comm, he]
    refine ⟨sup_step ?_ hw (sphere_line h e),
      ⟨insert e F.elt, F.finite.insert _, Set.insert_subset ?_ ?_, ?_⟩⟩
    · intro a ha b hb
      obtain ⟨c,rfl⟩ := mem_span_singleton.mp hb
      exact ho a ha c
    · exact mem_sup_right (mem_span_singleton_self _)
    · exact fun _ hx => mem_sup_left (F.sub hx)
    · intro P hP hs x hx
      obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp hx
      obtain ⟨c,rfl⟩ := mem_span_singleton.mp hz
      exact hP.add (F.lift P hP (fun _ ht => hs _ (Or.inr ht)) y hy)
        (hP.mul (hP.const _ c.property) (hs _ (Or.inl rfl))) (ho _ hy c)

lemma Spherical.frame [IsAlgClosed K] (h : Spherical v K) (hL : Curve K L) :
    Nonempty (Frame v K L) := by
  obtain ⟨x,hxL,hx⟩ := hL.exists_x
  let E := extFld hL.sub
  let z : E := ⟨x,hxL⟩
  have := hL.finite z hx
  have hz : Transcendental K z :=
    fun he => transc hx (he.algHom E.val)
  obtain ⟨V,hV,hg⟩ := exists_generates hz
  let W := V.map E.val.toLinearMap
  obtain ⟨F⟩ := (h.frame_submodule W ((Module.Finite.iff_fg.mp hV).map _)).2
  refine ⟨F.elt, F.finite, ?_, ?_⟩
  · intro a ha
    obtain ⟨f,_,rfl⟩ := F.sub ha
    exact f.property
  intro P hP hF a ha
  exact hg (fun f => P f) (fun f hf => F.lift P hP hF _ ⟨_,hf,rfl⟩)
    (fun _ _ => hP.mul) (fun _ => hP.inv) ⟨a,ha⟩

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H
