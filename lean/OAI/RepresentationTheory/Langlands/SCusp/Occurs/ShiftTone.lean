module

public import OAI.RepresentationTheory.Langlands.SCusp.Pitch
public import OAI.RepresentationTheory.Langlands.SCusp.Tint
public import OAI.NumberTheory.Langlands.SmRep.Twist

/-!
# Translating a symbol by a unitary twist
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open IsLocalRing

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n : Type} [Fintype n] [DecidableEq n]


variable [TotallyDisconnectedSpace (GP n K)] [LocallyCompactSpace (GP n K)]
    {π : SmRep (GP n K)} {Y : M n (resField K)} {p : Pulse (resField K)}

lemma Occurs.shift_tone {m : ℤ} (ht : 0 < (m : ℝ))
    (h : Occurs π p 0 m Y) (hp : ∀ a, ‖p.ψ a‖ = 1)
    (D : GP n K →ₜ* Kˣ) (hd : ∀ g, (D g).val = g.val.det)
    (z : resField K) :
    ∃ χ : Kˣ →ₜ* ℂˣ, (∀ x, ‖(χ x : ℂ)‖ = 1) ∧
      Occurs (π.twist (χ.comp D)) p 0 m (Y + z • (1 : M n (resField K))) := by
  obtain ⟨χ,hχ,hχ'⟩ := extends_shade p hp ht z
  obtain ⟨-,v,hv,hr⟩ := h
  refine ⟨χ,hχ,?_,v,hv,?_⟩
  · intro i j _
    rw [← integral_iff]
    exact ⟨-m,by simp [cost]⟩
  · intro g a hg
    have e : Foil m ((D g).val - 1) a.trace := by rw [hd]; exact Leap.det ht hg
    change (χ (D g) : ℂ) • π.ρ g v = _ • v
    rw [hχ' (D g) a.trace e,hr hg, smul_smul,flick,flick,
      add_mul,smul_mul_assoc,one_mul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul,p.add,mul_comm]

end OAI.RepresentationTheory.Langlands.SCusp
