module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Canonical

/-! # Alternate testers sharing a pencil -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence

open _root_.CategoryTheory DG Probe Filter

variable {ι : Type} [Fintype ι] (d : ι → ℕ)
variable (S T : Test ι)
variable {G : Graph} {A : Type} [Category A]
variable (R : Roll G S.Packet A) (P : Roll G T.Packet A)

/-- Axis pencil with common readings on possibly shorter live tails.
In particular applicable when `R.via p.f = P.via q.f`. -/
def Coupled :=
  ∃ (s : Lab.Stencil ι ι) (p : S.Pencil d s) (q : T.Pencil d s),
    (∀ x, s.label x = x) ∧ (∀ z, s.route z = z) ∧
    ∃ W : Roll G (Line ℚ d) A, (∀ i, ∀ᶠ t in probeHigh d, W.live i t) ∧
      Nonempty ((R.via p.f).Match W) ∧ Nonempty ((P.via q.f).Match W)

variable {d S T R P}

theorem Coupled.symm (h : Coupled d S T R P) : Coupled d T S P R := by
  obtain ⟨s,p,q,e,w,W,h,a,b⟩ := h
  exact ⟨s,q,p,e,w,W,h,b,a⟩

theorem Coupled.axis (h : Coupled d S T R P) : Axis d S := by
  obtain ⟨s,p,_,e,w,_⟩ := h
  exact ⟨s,e,w,⟨p⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Licence
