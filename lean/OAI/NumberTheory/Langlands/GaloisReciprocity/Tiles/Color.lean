module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Weave

/-!
# Heating an array

Incidence colorings of coordinates give tags; arbitrary temperature
colorings give a common additive chart through these tags.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

variable {S : Static} {A D : Alphabet} {I : Type}

open Classical in
def tint (p : I → Prop) (t : ℝ) : I → ℝ := fun i => if p i then t else 0

lemma tint_apply (p : I → Prop) [DecidablePred p] (t : ℝ) (i : I) :
    tint p t i = if p i then t else 0 := by
  by_cases h : p i <;> simp [tint,h]

structure ColorLaw (C : Climate S) (e : A ≃ (I → D)) (color : (I → ℝ) → S.Flag A) : Prop where
  add (u v : I → ℝ) : color (u+v) = color u + color v
  const (t : ℝ) : color (fun _ => t) = C.thermal A t
  shade (p : I → Prop) :
    ∃ (X : Alphabet) (r : Port X A),
      (∀ a b, r.get a = r.get b ↔ ∀ i, p i → e a i = e b i) ∧
      ∀ t : ℝ, color (tint p t) = C.tag r t

variable {C : Climate S}

private lemma empty [IsEmpty I] (h : C.Valid) (e : A ≃ (I → D)) :
    ∃ color, ColorLaw C e color := by
  have : Subsingleton A := ⟨fun _ _ => e.injective (Subsingleton.elim _ _)⟩
  have z (t : ℝ) : 0 = C.tag (.refl A) t := by
    have := h.pairing_tag (.refl A) t t
    rw [pairing_self,Nat.card_unique] at this
    symm; simpa using this
  refine ⟨fun _ => 0, ⟨fun _ _ => (add_zero _).symm, ?_, ?_⟩⟩
  · intro t; rw [←Climate.tag_refl]; exact z _
  · intro p
    exact ⟨_,.refl _, fun a b => ⟨fun _ i => isEmptyElim i, fun _ => Subsingleton.elim _ _⟩, z⟩

lemma exists_color [Fintype I] (h : C.Valid) (e : A ≃ (I → D)) :
    ∃ color, ColorLaw C e color := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I A with
  | h n ih =>
    cases isEmpty_or_nonempty I with
    | inl h0 => exact empty h e
    | inr h1 =>
      obtain ⟨i⟩ := h1
      let J := {j // j ≠ i}
      let B := Lab.ofFinite (J → D)
      let g : (D.prod B).Gate A := ⟨(e.trans (Equiv.piSplitAt i _)).symm, trivial⟩
      have lt : Fintype.card J < n :=
        hn ▸ Fintype.card_subtype_lt (show ¬i ≠ i from not_not.mpr rfl)
      obtain ⟨col,k⟩ := ih _ lt (A := B) (I := J) (.refl _) rfl
      let rest (u : I → ℝ) (j : J) := u j
      refine ⟨fun u => S.run g.port (C.thermal D (u i) ⋈ₛ col (rest u)), ?_, ?_, ?_⟩
      · intro u v
        rw [← Rack.run_add,weave_add,← h.thermal_add, ← k.add]
        rfl
      · intro t
        rw [show rest (fun _ => t) = (fun _ => t) from rfl, k.const,
          ← thermal_weave h, h.run_thermal_gate]
      intro p
      obtain ⟨X,r,eq,shade⟩ := k.shade (fun j => p j)
      have shade' (t : ℝ) : col (rest (tint p t)) = C.tag r t := shade t
      have tail (a b : A) : r.get (g.port.get a).2 = r.get (g.port.get b).2 ↔
          ∀ j : J, p j → e a j = e b j := eq _ _
      by_cases hp : p i
      · refine ⟨_, ((Port.refl D).prod r).trans g.port, ?_, ?_⟩
        · intro a b
          change (e a i, r.get (g.port.get a).2) = (e b i, r.get (g.port.get b).2) ↔ _
          rw [Prod.mk.injEq,tail]
          refine ⟨fun ⟨h1,h2⟩ j hj => ?_, fun k => ⟨k i hp, fun j => k j⟩⟩
          by_cases he : j = i
          · exact he ▸ h1
          · exact h2 ⟨j,he⟩ hj
        · intro t
          rw [shade', tint_apply, ite_eq_left hp, Climate.tag_trans, tag_prod h, Climate.tag_refl]
      · refine ⟨_, (r.trans (.right D B)).trans g.port, ?_, ?_⟩
        · intro a b
          exact (tail a b).trans ⟨fun k j hj => k ⟨j, fun e => hp (e ▸ hj)⟩ hj,
            fun k j => k j⟩
        · intro t
          rw [shade', tint_apply, ite_eq_right hp, h.thermal_zero, zero_weave,
            Climate.tag_trans, Climate.tag_trans]

open Classical in
def color (C : Climate S) (e : A ≃ (I → D)) : (I → ℝ) → S.Flag A :=
  if h : ∃ col, ColorLaw C e col then h.choose else fun _ => 0

lemma color_law [Fintype I] (h : C.Valid) (e : A ≃ (I → D)) : ColorLaw C e (color C e) := by
  unfold color
  rw [dite_eq_left (exists_color h e)]
  exact (exists_color h e).choose_spec

namespace ColorLaw

variable {e : A ≃ (I → D)} {col : (I → ℝ) → S.Flag A}

lemma zero (k : ColorLaw C e col) (h : C.Valid) : col 0 = 0 :=
  (k.const 0).trans (h.thermal_zero _)

lemma tint_fixed (k : ColorLaw C e col) (h : C.Valid)
    {g : Port A A} {p : I → Prop}
    (tri : ∀ a b : A, (∀ i, p i → e (g.get a) i = e (g.get b) i) ↔
      (∀ i, p i → e a i = e b i)) {t : ℝ} (ht : 0 ≤ t) :
    S.run g (col (tint p t)) = col (tint p t) := by
  obtain ⟨X,r,eq,u⟩ := k.shade p
  rw [u,← Climate.tag_trans]
  exact h.tag_eq_hot ht (fun a b => (eq _ _).trans ((tri a b).trans (eq _ _).symm))

lemma sum_fixed (k : ColorLaw C e col) (h : C.Valid) {g : Port A A}
    {J : Type} {f : J → I → ℝ}
    (hf : ∀ j, S.run g (col (f j)) = col (f j)) (s : Finset J) :
    S.run g (col (∑ j ∈ s, f j)) = col (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,k.zero h, Rack.run_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha,k.add,Rack.run_add,ih,hf]

end ColorLaw

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
