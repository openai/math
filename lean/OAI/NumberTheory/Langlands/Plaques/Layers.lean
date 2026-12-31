module

public import OAI.NumberTheory.Langlands.Plaques.WeightAction

/-!
# Layer cake for invariant simple weights

Bounds a weight payment just from the chips of invariant plaques.
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.Plaques

open Set MulOpposite

variable {J D : Type*} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
    {P : Plaques J D} {K : Subgroup J} {f : P.weights →ₗ[ℂ] ℂ}

/-- Level sets away from zero are small plaques. -/
private def Levels (P : Plaques J D) (w : BFun D) :=
  (range w).Finite ∧ ∀ s : Set ℂ, 0 ∉ s → w ⁻¹' s ∈ P.small

private lemma levels_add_chip {w : BFun D} (h : Levels P w)
    {a} (ha : a ∈ P.small) (z : ℂ) :
    Levels P (w + z • ind a) := by
  classical
  constructor
  · apply (h.1.union (h.1.image (· + z))).subset
    rintro _ ⟨x,rfl⟩
    by_cases hx : x ∈ a <;> simp [ind_apply,hx]
  intro s hs
  have H : ∀ t : Set ℂ, w ⁻¹' t ∩ a ∈ P.small := by
    intro t
    by_cases ht : 0 ∈ t
    · rw [inter_comm, ← Set.sdiff_compl, ← preimage_compl]
      exact P.ring.sdiff_mem ha (h.2 _ (not_not.mpr ht))
    · exact P.ring.inter_mem (h.2 _ ht) ha
  convert P.ring.union_mem (P.ring.sdiff_mem (h.2 s hs) ha) (H ((· + z) ⁻¹' s)) using 1
  ext x
  by_cases hx : x ∈ a <;> simp [ind_apply,hx]

private lemma levels_of_simple {w : BFun D} (h : w ∈ P.simple) :
    Levels P w := by
  have q0 : Levels P 0 :=
    ⟨finite_range_const, fun s hs => by
      convert P.ring.empty_mem; ext; simp [hs]⟩
  suffices ∀ v, Levels P v → Levels P (v + w) by simpa using this _ q0
  induction h using Submodule.closure_induction with
  | zero => simp
  | add _ _ _ _ x y => exact fun v h => by rw [← add_assoc]; exact y _ (x _ h)
  | smul_mem _ _ h => obtain ⟨_,ha,rfl⟩ := h; exact fun _ h => levels_add_chip h ha _

/-- Positive component: stack chips on strictly higher levels. -/
private lemma stack {B : ℝ} (hB : 0 ≤ B)
    (c : ∀ s (hs : s ∈ P.small), Fixed K s → ‖f (P.chip hs)‖ ≤ B)
    (w : BFun D) (l : Levels P w)
    (inv : ∀ j ∈ K, ∀ x, w (op j • x) = w x)
    (g : ℂ → ℝ) (g0 : g 0 = 0)
    (b : ∀ x, g (w x) ∈ Icc 0 ‖w‖) :
    ∃ v : P.weights, (∀ x, v.val x = (g (w x) : ℂ)) ∧ ‖f v‖ ≤ B * ‖w‖ := by
  classical
  -- Realize stacked values from 0 up through finite request, constant beyond.
  let u := g ∘ w
  have main (S : Finset ℝ) (cap : ℝ) (hcap : 0 ≤ cap)
      (below : ∀ x ∈ S, x ∈ Icc 0 cap) :
      ∃ a ∈ Icc 0 cap, ∃ v : P.weights,
        (∀ x, u x ∈ S → v.val x = (u x : ℂ)) ∧
        (∀ x, cap ≤ u x → v.val x = a) ∧ ‖f v‖ ≤ B * a := by
    induction S using Finset.induction_on_max generalizing cap with
    | empty => exact ⟨0, ⟨le_rfl,hcap⟩, 0, by simp⟩
    | insert t S lt ih =>
      have bt := below t (Finset.mem_insert_self ..)
      obtain ⟨a,ha,v,e,p,n⟩ := ih t bt.1 (fun x hx =>
        ⟨(below x (Finset.mem_insert_of_mem hx)).1,(lt x hx).le⟩)
      refine ⟨t,bt,?_⟩
      rcases bt.1.eq_or_lt with ht|ht
      · have : t = a := le_antisymm (ht ▸ ha.1) ha.2
        subst a
        exact ⟨v,fun x hx => by
          rcases Finset.mem_insert.mp hx with eq|mem
          · rw [p x eq.ge,eq]
          · exact e x mem,
          fun x hx => p x (bt.2.trans hx), n⟩
      let s := {x | t ≤ u x}
      have hs : s ∈ P.small := l.2 {z | t ≤ g z} (by simpa [g0])
      have fx : Fixed K s := by intro j hj; ext; simp [s,u,inv j hj]
      let q := v + ((t-a : ℝ) : ℂ) • P.chip hs
      have at_t : ∀ x, t ≤ u x → q.val x = t := fun x hx => by
        simp [q,p x hx,chip_val,ind_apply,(show x ∈ s from hx)]
      refine ⟨q, ?_, fun x hx => at_t x (bt.2.trans hx), ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with eq|mem
        · rw [at_t x eq.ge,eq]
        · have : x ∉ s := (lt _ mem).not_ge
          simp [q,e x mem,chip_val,ind_apply,this]
      · have d := sub_nonneg.mpr ha.2
        rw [show f q = _ from map_add f _ _, map_smul]
        refine (norm_add_le ..).trans ?_
        rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg d]
        exact (add_le_add n (mul_le_mul_of_nonneg_left (c s hs fx) d)).trans (by ring_nf; exact le_rfl)
  have fin : (range u).Finite := range_comp g w ▸ (l.1.image g)
  obtain ⟨_,a,v,e,_,n⟩ := main fin.toFinset ‖w‖ (norm_nonneg _) (fun _ h => by
    obtain ⟨x,rfl⟩ := fin.mem_toFinset.mp h; exact b x)
  exact ⟨v, fun x => e x (fin.mem_toFinset.mpr (mem_range_self x)),
    n.trans (mul_le_mul_of_nonneg_left a.2 hB)⟩

theorem norm_simple_fixed {B : ℝ}
    (c : ∀ s (hs : s ∈ P.small), Fixed K s → ‖f (P.chip hs)‖ ≤ B)
    (w : P.weights) (h : w.val ∈ P.simple)
    (inv : ∀ j ∈ K, ∀ x, w.val (op j • x) = w.val x) :
    ‖f w‖ ≤ 4 * B * ‖w‖ := by
  have pos := (norm_nonneg _).trans (c _ P.ring.empty_mem (fun _ _ => rfl))
  have aux (g : ℂ → ℝ) (d : ∀ z, |g z| ≤ ‖z‖) :
      ∃ v : P.weights, (∀ x, v.val x = (g (w.val x) : ℂ)) ∧ ‖f v‖ ≤ 2 * B * ‖w‖ := by
    have l := levels_of_simple h
    have g0 : g 0 = 0 := by simpa using d 0
    obtain ⟨u,eu,bu⟩ := stack pos c _ l inv (fun z => max (g z) 0) (by simp [g0])
      (fun x => ⟨le_max_right .., max_le
        ((le_abs_self _).trans ((d _).trans (norm_apply_le _ x))) (norm_nonneg _)⟩)
    obtain ⟨v,ev,bv⟩ := stack pos c _ l inv (fun z => max (-g z) 0) (by simp [g0])
      (fun x => ⟨le_max_right .., max_le
        ((neg_le_abs _).trans ((d _).trans (norm_apply_le _ x))) (norm_nonneg _)⟩)
    refine ⟨u - v, ?_, ?_⟩
    · intro x
      simp only [Submodule.coe_sub, BFun.sub_apply, eu,ev, ← Complex.ofReal_sub]
      congr 1
      grind
    · rw [map_sub,two_mul,add_mul]
      exact (norm_sub_le ..).trans (add_le_add bu bv)
  obtain ⟨u,eu,bu⟩ := aux _ Complex.abs_re_le_norm
  obtain ⟨v,ev,bv⟩ := aux _ Complex.abs_im_le_norm
  have eq : u + Complex.I • v = w := by ext; simp [eu,ev,mul_comm Complex.I]
  calc
    ‖f w‖ ≤ ‖f u‖ + ‖f v‖ := by
      rw [← eq,map_add,map_smul]
      exact (norm_add_le ..).trans (by rw [norm_smul, Complex.norm_I,one_mul])
    _ ≤ _ := by rw [show (4:ℝ)=2+2 by norm_num, add_mul, add_mul]; exact add_le_add bu bv

end OAI.NumberTheory.Langlands.Plaques
