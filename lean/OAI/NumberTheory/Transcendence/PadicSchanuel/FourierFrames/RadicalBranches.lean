module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.FrameConstruction
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals.Branches

/-!
# Distinguished roots of sheet coordinates

Choose endpoint roots using absolute-value branch conditions and prove their compatibility with
the sheet equations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames
open PolyAction Polylogarithm

variable {s : Shape} {N : ℕ} {c : s.Code} {i : s.Q}

def rise (ζ : ℂ) (r : s.Q → ℂ) (j : s.Sheet c i (ZMod N)) : ℂ :=
  -(ζ ^ (-j.2).val * monoEval j.1.val r)

/-- Input recipe at one site for an arithmetic port. -/
def endpointFamily (c : s.Code) (i : s.Q) (N : ℕ)
    (v : AbsoluteValue ℂ ℝ) (ζ : ℂ) (r : s.Q → ℂ) : EndpointRoots s c i N where
  r := r
  w j := Radicals.branchRoot N v (rise ζ r j)

namespace EndpointRoots

structure Settled (a : EndpointRoots s c i N) (v : AbsoluteValue ℂ ℝ) (ζ : ℂ) : Prop where
  ne (q) : a.r q ≠ 0
  branch (j) : Radicals.Branch N v (rise ζ a.r j) (a.w j)

variable {a : EndpointRoots s c i N} {v : AbsoluteValue ℂ ℝ} {ζ : ℂ} [NeZero N]

lemma Settled.good (h : a.Settled v ζ) : a.Good ζ :=
  ⟨h.ne, fun j => (h.branch j).ne, fun j => by
    rw [(h.branch j).pow, rise, sub_eq_add_neg]⟩

end EndpointRoots

lemma endpointRoots_compatible [NeZero N] {v : AbsoluteValue ℂ ℝ} {ζ : ℂ} {r : s.Q → ℂ}
    (hζ : IsPrimitiveRoot ζ N) (tame : Radicals.Tame N v)
    (hne : ∀ q, r q ≠ 0) (small : ∀ a ∈ s.active c i, v (monoEval a r) < 1) :
    (endpointFamily c i N v ζ r).Settled v ζ := by
  refine ⟨hne, fun j => Radicals.branchRoot_spec tame ?_⟩
  have h : v ζ = 1 := by
    apply pow_left_inj₀ (v.nonneg _) zero_le_one (NeZero.ne N) |>.mp
    rw [← map_pow, hζ.pow_eq_one, map_one, one_pow]
  rw [rise, v.map_neg, map_mul, map_pow, h, one_pow, one_mul]
  exact small _ j.1.property

end OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames
