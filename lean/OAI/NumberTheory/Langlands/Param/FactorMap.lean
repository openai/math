module

public import OAI.NumberTheory.Langlands.Param.Factors

/-!
# Transport of factors
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

theorem multiset_map_inj {α β : Type*} {f : α → β} {s t : Multiset α}
    (hf : ∀ x ∈ s, ∀ y ∈ t, f x = f y → x = y) (e : s.map f = t.map f) : s = t := by
  induction s using Multiset.induction_on generalizing t with
  | empty => symm; simpa using e.symm
  | cons x s ih =>
    rw [Multiset.map_cons] at e
    obtain ⟨y, hy, he⟩ := Multiset.mem_map.mp
      (show f x ∈ t.map f from e ▸ Multiset.mem_cons_self _ _)
    obtain rfl := hf x (Multiset.mem_cons_self ..) y hy he.symm
    obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hy
    rw [Multiset.map_cons, Multiset.cons_inj_right] at e
    rw [Multiset.cons_inj_right]
    exact ih (fun _ ha _ hb => hf _ (by simp [ha]) _ (by simp [hb])) e

section

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {F : Type*} [FunLike F (Param G) (Param H)] [AddMonoidHomClass F (Param G) (Param H)]
  (f : F)

/-- Effect of an additive map on factors, computed blockwise. -/
theorem factors_map_general (P : Param G) :
    (f P).factors = P.factors.bind (fun A => (f A).factors) := by
  induction P using simple_induction with
  | zero => simp
  | simple A ha => simp [ha.factors]
  | add _ _ h₁ h₂ => simp [h₁, h₂]

variable (hs : ∀ A : Param G, A.Simple → (f A).Simple)

include hs

theorem factors_map (P : Param G) :
    (f P).factors = P.factors.map f := by
  induction P using simple_induction with
  | zero => simp
  | simple A ha => simp [ha.factors, (hs A ha).factors]
  | add _ _ h₁ h₂ => simp [h₁, h₂]

theorem simple_map_iff (P : Param G) : (f P).Simple ↔ P.Simple := by
  refine ⟨fun h => ?_, hs P⟩
  have := congr_arg Multiset.card h.factors
  rw [factors_map f hs, Multiset.card_map, Multiset.card_singleton] at this
  obtain ⟨A, e⟩ := Multiset.card_eq_one.mp this
  exact (factors_singleton.mp e).2

theorem map_param_eq_zero (P : Param G) : f P = 0 ↔ P = 0 := by
  simp only [← factors_eq_zero, factors_map f hs, Multiset.map_eq_zero]

/-- Injectivity follows from injectivity on simples. -/
theorem injective_of_simple
    (hi : Set.InjOn f {A : Param G | A.Simple}) :
    Function.Injective f := by
  intro P Q h
  apply factors_injective
  have h' := congr_arg factors h
  simp only [factors_map f hs] at h'
  exact multiset_map_inj
    (fun _ ha _ hb => hi (simple_of_mem_factors ha) (simple_of_mem_factors hb)) h'

variable (hi : Function.Injective f)

include hi

theorem mult_map (P Q : Param G) : (f P).mult (f Q) = P.mult Q := by
  classical
  rw [mult_eq_count, factors_map f hs, mult_eq_count]
  exact Multiset.count_map_eq_count' _ _ hi _

theorem homDim_map (P Q : Param G) : (f P).homDim (f Q) = P.homDim Q := by
  rw [homDim_eq_sum, homDim_eq_sum, factors_map f hs, Multiset.map_map]
  simp only [Function.comp_def, mult_map f hs hi]

theorem le_map_iff (P Q : Param G) : f P ≤ f Q ↔ P ≤ Q := by
  constructor
  · intro h
    rw [le_iff_mult]
    intro A
    rw [← mult_map f hs hi A P, ← mult_map f hs hi A Q]
    exact (le_iff_mult ..).mp h _
  · exact fun h => by
      obtain ⟨R, rfl⟩ := h
      rw [map_add]
      exact le_self_add

end

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  (e : Param G ≃+ Param H) (P Q : Param G)

theorem Simple.equiv {P : Param G} (hp : P.Simple) : (e P).Simple := by
  rw [simple_iff]
  refine ⟨by simpa using hp.ne_zero, ?_⟩
  intro A B h
  have he : P = e.symm A + e.symm B := by simpa using congr_arg e.symm h
  simpa using (simple_iff.mp hp).2 _ _ he

theorem simple_equiv : (e P).Simple ↔ P.Simple :=
  simple_map_iff e (fun _ h => h.equiv e) P

theorem factors_equiv : (e P).factors = P.factors.map e :=
  factors_map e (fun _ h => h.equiv e) P

theorem mult_equiv : (e P).mult (e Q) = P.mult Q :=
  mult_map e (fun _ h => h.equiv e) e.injective P Q

theorem homDim_equiv : (e P).homDim (e Q) = P.homDim Q :=
  homDim_map e (fun _ h => h.equiv e) e.injective P Q

/-! ### Dual -/

section

variable [ContinuousInv G]

@[simp] theorem simple_dual : P.dual.Simple ↔ P.Simple := by
  simp only [simple_iff_homDim, homDim_dual]

@[simp] theorem factors_dual : P.dual.factors = P.factors.map dual :=
  factors_map dualHom (fun A => (simple_dual A).mpr) P

@[simp] theorem mult_dual : P.dual.mult Q.dual = P.mult Q :=
  mult_map dualHom (fun A => (simple_dual A).mpr) dual_involutive.injective P Q

@[simp] theorem dual_le_dual : P.dual ≤ Q.dual ↔ P ≤ Q :=
  le_map_iff dualHom (fun A => (simple_dual A).mpr) dual_involutive.injective P Q

end

end OAI.NumberTheory.Langlands.Param
