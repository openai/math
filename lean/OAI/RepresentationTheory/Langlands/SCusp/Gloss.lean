module

public import OAI.RepresentationTheory.Langlands.SCusp.Flick

/-!
# Dual symbol
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open IsLocalRing

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n : Type} [Fintype n] [DecidableEq n]


variable {p : Pulse (resField K)} {w : n → ℝ}
    {Y Z : M n (resField K)} {t : ℝ}

/-- If symbols agree against reverse tests, they agree. -/
lemma spectrum (hy : Ready w (-t) Y) (hz : Ready w (-t) Z)
    (e : ∀ B a, Film w w t B a → flick p Y a = flick p Z a) : Y = Z := by
  refine Matrix.ext fun i j => flick_detect p hy hz rfl fun h x => ?_
  obtain ⟨B,hB,-⟩ := lift_ready (ready_single h x)
  exact e B _ hB

/-- Match residue pulse at a given integral level. -/
def Tunes (p : Pulse (resField K)) (ψ : K → ℂ) (c : ℤ) : Prop :=
  ∀ x a, Foil c x a → ψ x = p.ψ a

lemma Tunes.reflect {ψ : K → ℂ} {c : ℤ} (hψ : Tunes p ψ c)
    (hy : Ready w (-t) Y) {A : M n K}
    (e : ∀ B a, Film w w t B a → ψ (A*B).trace = flick p Y a) :
    Film w w (c - t) A Y := by
  have d {s} {Z} (hz : Film w w (c - s) A Z) : Ready w (-s) Z := by
    have h := hz.ready
    have c0 : (((c : ℤ) : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_eq_zero_iff]; exact ⟨c, by simp⟩
    simpa [Ready,AddCircle.coe_sub, AddCircle.coe_neg, c0] using h
  have k : Clears w w (c-t) A := by
    by_contra hn
    obtain ⟨s,hs,Z,hZ,hz⟩ := worse hn
    apply hZ
    have hz' : Film w w (c - (c-s)) A Z := by simpa using hz
    refine spectrum (p:=p) (d hz') (ResidueMatrix.graded_zero _ _) fun B a hB => ?_
    have hc := (hz'.mul hB).trace
    rw [sub_add_cancel] at hc
    change p.ψ _ = _
    rw [← hψ _ _ hc, e B 0 (hB.drop (by linarith)), flick_zero,
      flick_swap p 0, flick_zero]
  obtain ⟨Z,hz⟩ := k
  have he : Z = Y := by
    refine spectrum (p:=p) (d hz) hy fun B a hB => ?_
    have hc := (hz.mul hB).trace
    rw [sub_add_cancel] at hc
    exact (hψ _ _ hc).symm.trans (e _ _ hB)
  exact he ▸ hz

end OAI.RepresentationTheory.Langlands.SCusp
