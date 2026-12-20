module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Sensor
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Module

section Linear

variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]

/-- No two-term Jordan obstruction. -/
def Trim (f : End L M) (S : Submodule L M) : Prop :=
  ∀ (a : L) (x y : M), x ∈ S → y ∈ S → f x - a • x = y → f y = a • y → y = 0

private lemma split_single [IsAlgClosed L] {f : End L M} {S P : Submodule L M}
    (ht : Trim f S) [Module.Finite L P] (hPS : P ≤ S) (hf : ∀ x ∈ P, f x ∈ P) :
    P ≤ ⨆ a, P ⊓ f.eigenspace a := by
  let g : End L P := f.restrict hf
  suffices h : (⊤ : Submodule L P) ≤
      Submodule.comap P.subtype (⨆ a, P ⊓ f.eigenspace a) from
    fun x hx => @h ⟨x, hx⟩ Submodule.mem_top
  refine (g.iSup_maxGenEigenspace_eq_top.ge.trans (iSup_le ?_))
  intro a x hx
  obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).mp hx
  have hl : P ⊓ f.eigenspace a ≤ ⨆ a, P ⊓ f.eigenspace a :=
    le_iSup (fun a => P ⊓ f.eigenspace a) a
  refine hl ⟨x.property, End.mem_eigenspace_iff.mpr ?_⟩

  clear hx
  induction k generalizing x with
  | zero =>
    rw [pow_zero, End.one_apply] at hk
    simp [hk]
  | succ k ih =>
    rw [pow_succ, End.mul_apply] at hk
    exact sub_eq_zero.mp (ht a x _ (hPS x.property) (hPS (((g - a • 1) x).property)) rfl (ih hk))

lemma diagonalize [IsAlgClosed L] {ι : Type*} (D : ι → End L M) {S P C : Submodule L M}
    (ht : ∀ i, Trim (D i) S)
    (hc : ∀ i j, Commute (D i) (D j)) (he : ∀ x ∈ S, (∀ i, ∃ a : L, D i x = a • x) → x ∈ C)
    (hfg : P.FG) (hPS : P ≤ S) (hP : ∀ i, ∀ x ∈ P, D i x ∈ P) :
    P ≤ C := by
  induction P using (measure (fun P : Submodule L M => finrank L P)).wf.induction with
  | h P ih =>
    by_cases hall : ∀ i, ∃ a, P ≤ (D i).eigenspace a
    · intro x hx
      refine he x (hPS hx) fun i => ?_
      obtain ⟨a, ha⟩ := hall i
      exact ⟨a, End.mem_eigenspace_iff.mp (ha hx)⟩
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    have := Module.Finite.of_fg hfg
    refine (split_single (ht i) hPS (hP i)).trans (iSup_le fun a => ?_)
    have hlt : P ⊓ (D i).eigenspace a < P :=
      lt_of_le_not_ge inf_le_left (fun h => hi a (h.trans inf_le_right))
    refine ih _ (Submodule.finrank_lt_finrank_of_lt hlt) (hfg.of_le hlt.le)
      (hlt.le.trans hPS) fun j x hx =>
        ⟨hP j _ hx.1, End.mapsTo_genEigenspace_of_comm (hc i j) a 1 hx.2⟩

end Linear

section Wave

variable {R L M : Type} [CommRing R] [Field L] [Algebra R L]
  [AddCommGroup M] [Module R M] [TopologicalSpace R] [TopologicalSpace L]
  [CompactSpace R] [ContinuousSMul R L] [ContinuousAdd L] [T1Space L] [IsAlgClosed L]
  {S : Submodule R M} {ι : Type*} {D : ι → End R M}

/-- Linear spanning by simultaneous eigen-waves. `A` will be a Frobenius test set. -/
lemma Sense.spectral (hS : Sense S)
    (hc : ∀ i j, Commute (D i) (D j)) (hd : ∀ i, ∀ x ∈ S, D i x ∈ S)
    (A : Set ι) (ht : ∀ i ∈ A, Trim (Wave.act L (D i)) (Wave.over L S))
    (ha : ∀ i (xs : Finset M), (∀ v ∈ xs, v ∈ S) →
      ∃ j ∈ A, ∀ v ∈ xs, D j v = D i v)
    (C : Submodule L (Wave R L M))
    (he : ∀ (x : Wave R L M) (a : ι → L), x ∈ Wave.over L S → x ≠ 0 →
        (∀ i, Wave.act L (D i) x = a i • x) → x ∈ C) :
    Wave.over L S ≤ C := by
  intro x hx
  obtain ⟨P, hfg, hxP, hPS, hP⟩ := hS.finite_orbit hx

  refine diagonalize (C := C) (fun i : A => Wave.act L (D i.1)) (fun i => ht _ i.2)
    (fun i j => (hc i.1 j.1).map _) ?_ (Module.Finite.iff_fg.mp hfg) hPS
    (fun i => hP _ (hd i.1)) hxP
  intro y hy hay
  by_cases hz : y = 0
  · rw [hz]; exact C.zero_mem
  have hall (i) : ∃ a : L, a • y = Wave.act L (D i) y := by
    refine Submodule.mem_span_singleton.mp (hS.closure hy (hd i) fun xs hxs => ?_)
    obtain ⟨j, hj, hji⟩ := ha i xs hxs
    obtain ⟨a, haj⟩ := hay ⟨j, hj⟩
    exact ⟨D j, hd j, hji, Submodule.mem_span_singleton.mpr ⟨a, haj.symm⟩⟩
  choose a ha' using hall
  exact he y a hy hz fun i => (ha' i).symm

end Wave
