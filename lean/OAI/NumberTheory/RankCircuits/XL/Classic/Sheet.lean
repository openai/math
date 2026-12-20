module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Music
public import OAI.NumberTheory.RankCircuits.XL.Classic.Score
public import OAI.NumberTheory.RankCircuits.XL.Auto.GammaCompat

/-! Level and notes. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open CongruenceSubgroup ModularForm UpperHalfPlane MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open Auto

namespace Music

def notes : Music →ₗ[ℂ] (ℕ → ℂ) := Tone.notes ∘ₗ Sect.evalL ℂ 1
def note (n : ℕ) := LinearMap.proj n ∘ₗ notes

theorem notes_apply (f : Music) : notes f = (f 1).notes := rfl
theorem note_eq (n : ℕ) (f : Music) : note n f = notes f n := rfl

abbrev Sheet (N : ℕ) (f : Music) : Prop := Fixed (Level.gamma1 N) f
abbrev Flagged (N : ℕ) (f : Music) : Prop := Fixed (Level.gamma0 N) f

variable {f : Music} {N : ℕ}

theorem Flagged.sheet (h : Flagged N f) : Sheet N f := h.mono (Level.gamma1_le_gamma0 N)
theorem Sheet.full (h : Sheet N f) : Fixed (Level.full N) f := h.mono (Level.full_le_gamma1 N)

theorem Sheet.sphere (h : Sheet N f) {q : Nat.Primes} (hq : ¬ q.val ∣ N) : Sph q f :=
  h.sph (Level.gamma1_of_not_dvd hq)

theorem atLevel {L : Level} {Γ : Subgroup SG}
    (h : Fixed L f) (le : ∀ γ ∈ Γ, sgK γ ∈ L.ka) : (f 1).At Γ := by
  rw [Tone.at_iff]
  intro γ hγ
  rw [← f.equiv, irat_sgQ, mul_one, ← one_mul (ig _), ← Sect.shift_apply, h.eq_ig (le γ hγ)]

variable [NeZero N]

theorem Flagged.tone (h : Flagged N f) : (f 1).At (Gamma0 N) :=
  atLevel h (fun γ => (sgK_mem_gamma0 N γ).mpr)

theorem Sheet.tone (h : Sheet N f) : (f 1).At (Gamma1 N) :=
  atLevel h (fun γ => (sgK_mem_gamma1 N γ).mpr)

theorem Sheet.score (h : Sheet N f) : Score (f 1).val (notes f) := Tone.score h.tone

theorem Sheet.note_zero (h : Sheet N f) : note 0 f = Tone.lim (f 1) :=
  Tone.notes_zero h.tone

theorem Sheet.note_zero_cusp (h : Sheet N f) (hc : Cusp f) : note 0 f = 0 :=
  h.note_zero.trans (cusp_iff_lim.mp hc _)

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
