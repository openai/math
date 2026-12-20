module

public import OAI.NumberTheory.ShaAV.AG.CI.Theory
import OAI.NumberTheory.ShaAV.AG.CI.BaseFree
import OAI.NumberTheory.ShaAV.AG.CI.Separator
import OAI.NumberTheory.ShaAV.AG.CI.Interpolation

/-!
# Uniform interpolation

Applying the separator construction to common zeros of a transverse system.
-/

public section

namespace SAV.CI

open MvPolynomial

variable (X : PV)

private lemma separators (G : Generators X) {ι : Type*} {d D : ℕ} {f : ι → X → ℂ}
    (hG : G.bound ≤ D) (hd : d ≤ D)
    (hf : ∀ i, f i ∈ X.forms d) (ht : X.Transverse d f) :
    Nonempty (Separators X d f (Fintype.card X.ι * D)) := by
  choose P hP he using fun i => X.mem_forms.mp (hf i)
  let J := Ideal.span (Set.range (Sum.elim G.poly P))
  have tangent (x : zeros f) (v : X.ι → ℂ) (vs : v (X.lead x) = 0)
      (hv : ∀ {n} {p : MvPolynomial X.ι ℂ}, n ≤ D + 1 → p.IsHomogeneous n →
        p ∈ J → eval (X.coord x) p = 0 → dPol p (X.coord x) v = 0) :
      v = 0 := by
    have hgen : ∀ p ∈ Set.range G.poly, ∃ n, p.IsHomogeneous n := by
      rintro _ ⟨i,rfl⟩
      exact ⟨_, G.homogeneous i⟩
    refine ht x x.property P hP he v ((X.mem_tangent_of_generators G.span hgen).mpr
      ⟨vs, ?_⟩) ?_
    · rintro _ ⟨i,rfl⟩
      refine hv ((G.le_bound i).trans (hG.trans (Nat.le_succ _))) (G.homogeneous i)
        (Ideal.subset_span ⟨.inl i,rfl⟩) ?_
      rw [← X.ev_apply, G.ev, Pi.zero_apply]
    · intro i
      refine hv (hd.trans (Nat.le_succ _)) (hP i) (Ideal.subset_span ⟨.inr i,rfl⟩) ?_
      rw [← X.ev_apply, he]
      exact x.property i
  choose b hb hval hmul using fun x : zeros f => separator (X.coord_lead x) (tangent x)
  refine ⟨⟨fun x => X.ev (b x), fun x => X.ev_mem (hb x), fun x => ?_, ?_⟩⟩
  · rw [X.ev_apply, hval]
  · intro x n g hg hv
    obtain ⟨p,hp,rfl⟩ := X.mem_forms.mp hg
    rw [← map_mul]
    exact G.ev_mul_span hP he (hp.mul (hb x)) (hmul x hp ((X.ev_apply p x).symm.trans hv))

/-- Uniform interpolation bound. -/
lemma exists_bound : ∃ r ≥ 2, Bound X r := by
  obtain ⟨G⟩ : Nonempty (Generators X) := inferInstance
  obtain ⟨c,hc,hfree⟩ := X.exists_baseFree_mixed
  let a := Fintype.card X.ι * (G.bound + 1)
  refine ⟨c * (a + 1) + 2, Nat.le_add_left _ _, ?_⟩
  intro d ι f m hd hf ht hm
  have hG : G.bound ≤ (G.bound + 1) * d :=
    le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hd)
  obtain ⟨s⟩ := separators X G hG (Nat.le_mul_of_pos_left d (Nat.succ_pos _)) hf ht
  have he : Fintype.card X.ι * ((G.bound + 1) * d) ≤ (a + 1) * d := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hm' : c * ((a + 1) * d) ≤ m := by
    rw [← mul_assoc]
    exact le_trans (Nat.mul_le_mul_right d (Nat.le_add_right _ _)) hm
  refine s.interp (he.trans ((Nat.le_mul_of_pos_left _ hc).trans hm'))
    (hfree (Nat.mul_pos (Nat.succ_pos _) hd) ?_ hm' ?_ s.free)
  · rintro (i | i)
    · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    · exact he
  · rintro (i | i)
    · exact hf i
    · exact s.mem i

end SAV.CI
