module
public import OAI.NumberTheory.RankCircuits.Crystal.Radius
public import Mathlib.Algebra.Field.Subfield.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
namespace Fog

variable {p : Fog}


private theorem tight_pick {a b c : ℂ} (ha : p.B 0 a) (hb : p.B 0 b) (hc : p.B 0 c)
    (h : p.Tight 0 (a + b*c)) : p.Tight 0 a ∨ p.Tight 0 b := by
  have ht := p.nonarch a (b*c)
  rw [h] at ht
  rcases le_max_iff.mp ht with h|h
  · exact .inl (le_antisymm ha h)
  · refine .inr (le_antisymm hb (h.trans ?_))
    rw [map_mul]
    exact mul_le_of_le_one_right (p.v.nonneg _) (p.ble.mp hc)

/-- Choosing a residue avoiding a family of affine hyperplanes
(here on a line). -/
private theorem choose_shift {J R : Type*} [Fintype J] [Fintype R]
    (hcard : Fintype.card J < Fintype.card R)
    (s : R → ℂ) (sb : ∀ t, p.B 0 (s t)) (sep : ∀ t t', t ≠ t' → p.Tight 0 (s t - s t'))
    (a b : J → ℂ) (ha : ∀ j, p.B 0 (a j)) (hb : ∀ j, p.B 0 (b j)) :
    ∃ t, ∀ j, p.Tight 0 (a j) ∨ p.Tight 0 (b j) →
      p.Tight 0 (a j + b j * s t) := by
  by_contra! H
  choose j h₁ h₂ using H
  obtain ⟨t,t',hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt j hcard
  have E := h₂ t'
  rw [← he] at E
  let u := j t
  let F := fun t => a u + b u * s t
  have fb (x) : p.B 0 (F x) := (ha _).add ((hb _).lmul (sb _))
  have nb : ¬ p.Tight 0 (b u) := by
    intro h
    have ht : p.Tight 0 (F t - F t') := by
      dsimp [F]
      rw [add_sub_add_left_eq_sub, ← mul_sub]
      exact h.mul₀ (sep _ _ hne)
    have hi := p.nonarch (F t) (-(F t'))
    rw [← sub_eq_add_neg, ht, p.v.map_neg] at hi
    rcases le_max_iff.mp hi with hi|hi
    · exact h₂ t (le_antisymm (fb _) hi)
    · exact E (le_antisymm (fb _) hi)
  have ht : p.Tight 0 (F t + b u * -s t) := by
    dsimp [F]
    rw [mul_neg,add_neg_cancel_right]
    exact (h₁ t).resolve_right nb
  exact h₂ t ((tight_pick (fb _) (hb _) (sb t).neg ht).resolve_right nb)

/-- Gaussian elimination descent with simultaneous unit constraints.

Given linear maps over K, and x over ℂ mapping to integral elements,
there exists y over K mapping to integral elements, unit wherever the
image of x is a unit. Requires more distinct residues in K than
coordinates of the output vector. -/
theorem descend {J R I : Type*} [Fintype J] [Fintype R]
    (K : Subfield ℂ) (hcard : Fintype.card J < Fintype.card R)
    (s : R → ℂ) (sb : ∀ t, p.B 0 (s t)) (sk : ∀ t, s t ∈ K)
    (sep : ∀ t t', t ≠ t' → p.Tight 0 (s t - s t'))
    (S : Finset I) (A : J → I → ℂ) (hA : ∀ j i, A j i ∈ K)
    (x : I → ℂ) (hx : ∀ j, p.B 0 (∑ i ∈ S, A j i * x i)) :
    ∃ y : I → ℂ, (∀ i, y i ∈ K) ∧
      (∀ j, p.B 0 (∑ i ∈ S, A j i * y i)) ∧
      (∀ j, p.Tight 0 (∑ i ∈ S, A j i * x i) → p.Tight 0 (∑ i ∈ S, A j i * y i)) := by
  classical
  induction S using Finset.induction_on generalizing A with
  | empty => exact ⟨0,fun _ => K.zero_mem, by simpa, by simp⟩
  | @insert k S hk ih =>
    by_cases h : ∀ j, A j k = 0
    · simp only [Finset.sum_insert hk,h,zero_mul,zero_add] at hx ⊢
      exact ih A hA hx
    push Not at h
    obtain ⟨j,hj⟩ := h
    obtain ⟨r,_,hr⟩ := Finset.exists_max_image Finset.univ (fun t => p.v (A t k)) ⟨j,Finset.mem_univ _⟩
    have vr : 0 < p.v (A r k) :=
      lt_of_lt_of_le (p.v.pos hj) (hr _ (Finset.mem_univ _))
    have er : A r k ≠ 0 := fun h => vr.ne (by rw [h,map_zero])
    let b t := A t k / A r k
    have vb (t) : p.B 0 (b t) := by
      rw [p.ble]
      dsimp [b]
      rw [map_div₀]
      exact (div_le_one vr).2 (hr _ (Finset.mem_univ _))
    let C t i := A t i - b t * A r i
    let L t (z : I → ℂ) := ∑ i ∈ insert k S, A t i * z i
    let R' t (z : I → ℂ) := ∑ i ∈ S, C t i * z i
    have eqn t z : L t z = R' t z + b t * L r z := by
      have van : C t k = 0 := by
        dsimp [C,b]
        rw [div_mul_cancel₀ _ er,sub_self]
      have : R' t z = ∑ i ∈ insert k S, C t i * z i := by
        simp [Finset.sum_insert hk,van,R']
      rw [this]
      simp only [C,L,sub_mul,mul_assoc,Finset.sum_sub_distrib, ← Finset.mul_sum,
        sub_add_cancel]
    have vx (t) : p.B 0 (R' t x) := by
      rw [eq_sub_of_add_eq (eqn t x).symm]
      exact (hx t).sub ((vb t).lmul (hx r))
    obtain ⟨z,kz,vz,ez⟩ := ih C
      (fun t i => K.sub_mem (hA ..) (K.mul_mem (K.div_mem (hA ..) (hA ..)) (hA ..))) vx
    obtain ⟨u,ok⟩ := choose_shift hcard s sb sep (fun t => R' t z) b vz vb
    let r0 := ∑ i ∈ S, A r i * z i
    have hr0 : r0 ∈ K := K.sum_mem fun i _ => K.mul_mem (hA ..) (kz i)
    let y i := if i = k then (s u - r0)/A r k else z i
    have py t : L t y = R' t z + b t * s u := by
      rw [eqn]
      have shift {f : I → ℂ} : ∑ i ∈ S, f i * y i = ∑ i ∈ S, f i * z i := by
        refine Finset.sum_congr rfl fun i h => ?_
        simp [y,show i ≠ k from fun e => hk (e ▸ h)]
      have : L r y = s u := by
        unfold L
        rw [Finset.sum_insert hk,shift]
        rw [show y k = (s u - r0)/A r k by simp [y], mul_div_cancel₀ _ er]
        exact sub_add_cancel ..
      rw [this]; unfold R'; rw [shift]
    refine ⟨y,?_,?_,?_⟩
    · intro i
      unfold y; split
      · exact K.div_mem (K.sub_mem (sk _) hr0) (hA ..)
      · exact kz i
    · intro t
      change p.B 0 (L t y)
      rw [py]
      exact (vz t).add ((vb t).lmul (sb _))
    · intro t
      change p.Tight 0 (L t x) → p.Tight 0 (L t y)
      rw [py,eqn t x]
      intro h
      exact ok t ((tight_pick (vx t) (vb t) (hx r) h).imp_left (ez t))

end Fog
end OAI.NumberTheory.RankCircuits.Crystal
