module

public import OAI.NumberTheory.Langlands.Probe.Repaint
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Stacking price models
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory DG Euler Filter Topology

variable {ι κ : Type}

/-- Stacked family of evaluations, outer axes on the left. -/
def stack {G : Type} {C B A : TriCat.{0}}
    (Γ : (ι → G) → C ⥤ B) (Δ : (κ → G) → B ⥤ A)
    (x : ι ⊕ κ → G) : C ⥤ A :=
  Γ (x ∘ Sum.inl) ⋙ Δ (x ∘ Sum.inr)

/-- If one chooses all heights bigger than a given bound, there's room for a grid. -/
lemma grid_room (d : ι → ℕ) {S : Set (ι → ℂ)}
    (H : ℝ) (h : ∀ z, (∀ i, H < (z i).im) → z ∈ S) :
    ∃ y : ∀ i, Fin (d i + 1) → ℂ, (∀ i, Function.Injective (y i)) ∧
      ∀ j : BoxPt d, (fun i => y i (j i)) ∈ S := by
  refine ⟨fun i t => ⟨(t : ℕ),H+1⟩, fun i s t e => ?_, fun j => h _ (fun _ =>
    lt_add_of_pos_right _ one_pos)⟩
  have : ((s:ℕ):ℝ) = (t:ℕ) := congrArg Complex.re e
  exact Fin.ext (by exact_mod_cast this)

lemma upper_sum {z : ι ⊕ κ → ℂ} (hz : z ∈ upper) :
    z ∘ Sum.inl ∈ upper ∧ z ∘ Sum.inr ∈ upper :=
  ⟨fun _ => hz _, fun _ => hz _⟩

/-- Recovering phases nested near y. -/
lemma stack_eventually {G : Type} [TopologicalSpace G]
    {y : ι ⊕ κ → G} {p : (ι ⊕ κ → G) → Prop}
    (h : ∀ᶠ x in 𝓝 y, p x) :
    ∀ᶠ x in 𝓝 (y ∘ Sum.inl), ∀ᶠ z in 𝓝 (y ∘ Sum.inr), p (Sum.elim x z) := by
  have c : Continuous (fun u : (ι → G) × (κ → G) => Sum.elim u.1 u.2) := by
    refine continuous_pi ?_
    rintro (i | i)
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply i).comp continuous_snd
  have t := c.tendsto (y ∘ Sum.inl, y ∘ Sum.inr)
  rw [show Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y from
    funext (by rintro (_|_) <;> rfl), nhds_prod_eq] at t
  obtain ⟨U,hU,V,hV,k⟩ := mem_prod_iff.mp (t.eventually h)
  exact (eventually_mem_set.mpr hU).mono fun x hx =>
    (eventually_mem_set.mpr hV).mono fun z hz => @k (x,z) ⟨hx,hz⟩

variable [Fintype ι] [Fintype κ]

lemma right_sum (d : ι → ℕ) (e : κ → ℕ) (z x) :
    right (Sum.elim d e) z x =
      right d (z ∘ Sum.inl) (x ∘ Sum.inl) + right e (z ∘ Sum.inr) (x ∘ Sum.inr) :=
  Fintype.sum_sum_type _

lemma left_sum (d : ι → ℕ) (e : κ → ℕ) (z x) :
    left (Sum.elim d e) z x =
      left d (z ∘ Sum.inl) (x ∘ Sum.inl) + left e (z ∘ Sum.inr) (x ∘ Sum.inr) :=
  Fintype.sum_sum_type _

variable {d : ι → ℕ} {e : κ → ℕ} {B A : TriCat.{0}}
  {Δ : (κ → ℚ) → B ⥤ A} {P : Price A} {Q : (κ → ℂ) → Price B}

section

variable {C : TriCat.{0}} {Γ : (ι → ℚ) → C ⥤ B}
    {V : (κ → ℂ) → (ι → ℂ) → Price C}

lemma View.stack_of_continuousOn
    (inner : View e Δ P Q) (outer : ∀ w, View d Γ (Q w) (V w))
    (cont : ContinuousOn (fun z => V (z ∘ Sum.inr) (z ∘ Sum.inl)) upper) :
    View (Sum.elim d e) (stack Γ Δ) P (fun z => V (z ∘ Sum.inr) (z ∘ Sum.inl)) where
  exact _ := TriCat.Exact.comp ((outer 0).exact _) (inner.exact _)
  complete _ := (outer _).complete _
  continuousOn := cont
  charge X := by
    obtain ⟨y,hy,mem⟩ := grid_room (S := upper) e 0 (fun _ h => h)
    refine Stamp.glue (fun _ hz => upper_sum hz)
      (fun x w => (Q w).Z ((Γ x).obj X))
      (fun x => inner.stamp ((Γ x).obj X)) (fun w _ => (outer w).stamp X)
      (fun _ j => (j : ℕ)) ?_ y hy mem
    intro i j k h
    simpa [Function.comp_def, Fin.ext_iff] using h
  eval_ge hz x h := by
    obtain ⟨a,b⟩ := upper_sum hz
    rw [right_sum, ← sub_sub]
    exact inner.eval_ge b _ ((outer _).eval_ge a _ h)
  eval_low hz x h := by
    obtain ⟨a,b⟩ := upper_sum hz
    rw [left_sum, ← add_assoc]
    exact inner.eval_low b _ ((outer _).eval_low a _ h)
  eval_mass {z} hz x := by
    obtain ⟨a,b⟩ := upper_sum hz
    obtain ⟨K,k,u⟩ := inner.eval_mass b (x ∘ Sum.inr)
    obtain ⟨L,l,v⟩ := (outer (z ∘ Sum.inr)).eval_mass a (x ∘ Sum.inl)
    refine ⟨K*L,mul_pos k l,fun X => ?_⟩
    rw [mul_assoc]
    exact (u _).trans (mul_le_mul_of_nonneg_left (v X) k.le)

lemma Model.stack_of_continuousOn
    (inner : Model e Δ P Q) (outer : ∀ w, Model d Γ (Q w) (V w))
    (cont : ContinuousOn (fun z => V (z ∘ Sum.inr) (z ∘ Sum.inl)) upper) :
    Model (Sum.elim d e) (stack Γ Δ) P (fun z => V (z ∘ Sum.inr) (z ∘ Sum.inl)) where
  toView := inner.toView.stack_of_continuousOn (fun w => (outer w).toView) cont
  recover_ge hz y h := by
    obtain ⟨a,b⟩ := upper_sum hz
    rw [left_sum, add_comm, ← sub_sub]
    exact (outer _).recover_ge a _ ((stack_eventually h).mono
      (fun _ hx => inner.recover_ge b _ hx))
  recover_low hz y h := by
    obtain ⟨a,b⟩ := upper_sum hz
    rw [right_sum, add_comm (right ..), ← add_assoc]
    exact (outer _).recover_low a _ ((stack_eventually h).mono
      (fun _ hx => inner.recover_low b _ hx))
  recover_mass {z} hz := by
    obtain ⟨a,b⟩ := upper_sum hz
    obtain ⟨s,K,k,u⟩ := (outer (z ∘ Sum.inr)).recover_mass a
    obtain ⟨t,L,l,v⟩ := inner.recover_mass b
    classical
    refine ⟨s.biUnion (fun x => t.image (Sum.elim x)), K*L, mul_pos k l, fun X e he h => ?_⟩
    rw [mul_assoc]
    refine u _ _ (mul_nonneg l.le he) (fun x hx => v _ _ he (fun y hy => ?_))
    exact h (Sum.elim x y) (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image_of_mem _ hy⟩)

end

variable [ComparisonAPI] {C : DGCat.{0}} [Stable C]
  {Γ : (ι → ℚ) → C.triCat ⥤ B}
  {V : (κ → ℂ) → (ι → ℂ) → Price C.triCat}

private lemma stack_cont (inner : View e Δ P Q)
    (outer : ∀ w, Model d Γ (Q w) (V w)) :
    ContinuousOn (fun z => V (z ∘ Sum.inr) (z ∘ Sum.inl)) upper := by
  intro z hz
  let l := 𝓝[upper] z
  have c : Continuous (fun x : ι ⊕ κ → ℂ => x ∘ Sum.inl) :=
    continuous_pi (fun _ => continuous_apply _)
  have b : Continuous (fun x : ι ⊕ κ → ℂ => x ∘ Sum.inr) :=
    continuous_pi (fun _ => continuous_apply _)
  have a : ContinuousOn (fun z => Q (z ∘ Sum.inr)) (upper (ι := ι ⊕ κ)) :=
    inner.continuousOn.comp b.continuousOn (fun _ h => (upper_sum h).2)
  exact (outer _).toView.tendsto (l := l)
    (Eventually.of_forall fun x => outer (x ∘ Sum.inr)) (a z hz)
    (upper_sum hz).1 ((eventually_mem_nhdsWithin).mono fun _ h => (upper_sum h).1)
    c.continuousWithinAt

lemma View.stack (inner : View e Δ P Q)
    (outer : ∀ w, Model d Γ (Q w) (V w)) :
    View (Sum.elim d e) (Probe.stack Γ Δ) P (fun z => V (z ∘ Sum.inr) (z ∘ Sum.inl)) :=
  inner.stack_of_continuousOn (fun w => (outer w).toView) (stack_cont inner outer)

lemma Model.stack (inner : Model e Δ P Q)
    (outer : ∀ w, Model d Γ (Q w) (V w)) :
    Model (Sum.elim d e) (Probe.stack Γ Δ) P (fun z => V (z ∘ Sum.inr) (z ∘ Sum.inl)) :=
  inner.stack_of_continuousOn outer (stack_cont inner.toView outer)

lemma Priced.stack_model (inner : Priced e Δ) (outer : Priced d Γ)
    (P : {p : Price A // p.Complete}) :
    Model (Sum.elim d e) (Probe.stack Γ Δ) P.val
      (fun z => outer.price (inner.run P (z ∘ Sum.inr)) (z ∘ Sum.inl)) :=
  (inner.model P).stack (V := fun w => outer.price (inner.run P w)) fun w => outer.model (inner.run P w)

lemma Priced.stack (inner : Priced e Δ) (outer : Priced d Γ) :
    Priced (Sum.elim d e) (Probe.stack Γ Δ) :=
  fun P => ⟨_, inner.stack_model outer P⟩

end OAI.NumberTheory.Langlands.Probe
