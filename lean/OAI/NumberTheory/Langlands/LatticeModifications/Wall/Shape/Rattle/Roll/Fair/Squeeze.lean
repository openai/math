module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hdr.Second
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Edition.Pinches.Pinch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flame

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Ordnance

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {r : S.Rattle}
    {A : Ordnance S} {B : Ordnance r.dst}
    {σ τ ρ : Type} [Finite σ] [Finite τ]
    {dA : Dial S σ} {dB : Dial r.dst τ}
    {E : A.Edition ρ} {g : (σ → ℚ) →ₗ[ℚ] (ρ → ℚ)} {f : (τ → ℚ) →ₗ[ℚ] (ρ → ℚ)}
    {h : r.Flame A} {m n : ℕ} {p : r.Roll A h.M B m n}

lemma Roll.Fair.pinches (t : p.Fair h) (v : h.Ok) (b : A.Body)
    (k : h.Meets dA dB E g f) :
    E.Pinches dB f p.arch where
  nonneg := k.right.nonneg
  lit := k.right.lit
  eq w := by
    refine ⟨EPicR.pull p.back.special.gdMap (h.price (dB.width w ∘ r.perm)), ?_, ?_⟩
    · have s := t.seam (dB.width w ∘ r.perm)
      rw [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] at s
      exact s
    · intro _ X ok j unit _
      rw [k.right.eq X (k.on ok)]
      exact Hdr.Seam.right v.valid.toValid b _ rfl _ unit _

end Shape.Rattle
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
