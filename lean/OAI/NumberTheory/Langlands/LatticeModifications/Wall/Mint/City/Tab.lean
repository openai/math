module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Tender

/-! # Tabbing exponential costs -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City.{u} S σ T} {i j : C.Site}

variable {ι : Type} [Finite ι]

open Collapse

def tab (V : Set (ι → ℝ)) (n : ℕ) : Submodule ℂ (MvPolynomial ι ℂ) where
  carrier := {p | ∃ c, Cost V n p c}
  zero_mem' := ⟨_,.zero⟩
  add_mem' := by rintro _ _ ⟨_,a⟩ ⟨_,b⟩; exact ⟨_,a.add b⟩
  smul_mem' := by rintro _ _ ⟨_,a⟩; exact ⟨_,a.smul _⟩

lemma tab_step {V n p} (a : p ∈ tab (ι:=ι) V n) {x} (h : x ∈ Submodule.span ℝ V) :
    Euler.dir (Lab.rc x) * p ∈ tab V (n+1) := by
  obtain ⟨_,k⟩ := a
  induction h using Submodule.span_induction with
  | mem _ h => exact ⟨_,k.step h⟩
  | zero => simp
  | add _ _ _ _ h g =>
    rw [map_add,map_add,add_mul]; exact (tab _ _).add_mem h g
  | smul _ _ _ h =>
    rw [map_smul, ← IsScalarTower.algebraMap_smul ℂ, map_smul, smul_mul_assoc]
    exact (tab _ _).smul_mem _ h

lemma tab_exp {V} {x : ι → ℝ} (h : x ∈ Submodule.span ℝ V) (n) :
    expPart n x ∈ tab V n := by
  refine ((tab _ _).restrictScalars ℚ).smul_mem _ ?_
  induction n with
  | zero => rw [pow_zero]; exact ⟨_,.one⟩
  | succ _ g => rw [pow_succ']; exact tab_step g h

abbrev plus (i : C.Site) (D : i.Q.Pixel) :=
  Basic i ∪ i.Q.v '' coins True i D

lemma plus_span (D : i.Q.Pixel) :
    Submodule.span ℝ (plus i D) = purse True i D := by
  rw [plus,Basic,Submodule.span_union,Submodule.span_eq]
  rfl

variable [Finite σ] {z : i.Q.Pixel}

omit [Finite σ] in
lemma quote {W : Wallet i} {L} (a : Fits W L) (z : i.Q.Pixel) :
    ∃ v ∈ W, EPicR.cls (L.pull z.map) = i.Q.value z v :=
  let ⟨v,m,e⟩ := a.elim
  ⟨v,m, by rw [← EPicR.pull_cls,← e]; rfl⟩

lemma Chip.tabbed {D x} (h : Chip (purse True i D) z x) (n) :
    ∃ p ∈ tab (plus i D) n, (i.spot z).Match (i.Q.value z) n x p := by
  rw [← plus_span] at h
  induction h with
  | zero => exact ⟨_,Submodule.zero_mem _,.zero⟩
  | add _ _ a b =>
    obtain ⟨_,u,v⟩ := a
    obtain ⟨_,s,t⟩ := b
    exact ⟨_,(tab _ _).add_mem u s,v.add t⟩
  | smul _ _ a =>
    obtain ⟨_,u,v⟩ := a
    exact ⟨_,((tab _ _).restrictScalars ℚ).smul_mem _ u,v.smul _⟩
  | line _ a =>
    obtain ⟨_,r,e⟩ := quote a z
    exact ⟨_,tab_exp r n,.line _ _ e⟩
  | slice s _ b a =>
    obtain ⟨_,r,e⟩ := quote a z
    have u := neg_mem b
    have g : EPicR.cls (s.stamp.L.pull z.map) = i.Q.value z (-i.Q.v s.d) := by
      have h : i.Q.H (-i.Q.v s.d) = _ := s.wt
      rw [← EPicR.pull_cls,← h]
      rfl
    exact ⟨_,(tab _ _).sub_mem (tab_exp r _) (tab_exp (add_mem r u) _), .slice _ _ _ e g⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
