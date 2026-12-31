module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPostmark
import OAI.NumberTheory.Langlands.AG.PointEq
public import Mathlib.Topology.LocallyConstant.Basic

/-! # Recovering the postmark -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Postmark
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] [PostmarkAPI p k n E]
    {σ : E ≃ E} {a : ℕ}

private lemma eq_pt (x y : (pt k).Pt) : x = y := by
  apply injective_ptMap (ptIso k).hom
  apply (ptSpec _).injective
  change (_ : PrimeSpectrum k) = _
  exact Subsingleton.elim ..

def read (x : (pegs p k n σ a).Pt) : Postmark p k n σ a :=
  (PostmarkAPI.cover _ _ x).choose

lemma read_eq (x : (pegs p k n σ a).Pt) (z) :
    read x = z ↔ x ∈ Set.range (ptMap z.peg) := by
  have h : x ∈ Set.range (ptMap (read x).peg) := (PostmarkAPI.cover _ _ x).choose_spec
  refine ⟨fun e => e ▸ h, fun hx => ?_⟩
  obtain ⟨_,e⟩ := (PostmarkAPI.open_peg z).exists_lift (read x).peg (by
    obtain ⟨y,hy⟩ := h
    rintro _ ⟨t,rfl⟩
    rw [eq_pt t y, hy]
    exact hx)
  exact peg_ext _ _ e.symm

lemma read_locally_constant :
    IsLocallyConstant (read (p:=p) (k:=k) (n:=n) (σ:=σ) (a:=a)) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro y
  rw [show read ⁻¹' {y} = _ from Set.ext fun x => read_eq x y]
  exact (PostmarkAPI.open_peg y).isOpen

end OAI.NumberTheory.Langlands.LatticeModifications.Postmark

