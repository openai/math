module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Lab
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Offer

/-!
# Arithmetic pressure lab

Finite durations. Width horizon tends to infinity; duration
sufficiently long for this horizon, as specified in `minDuration` or `FlatDuration`.
Using *one duration* for all chips, in physical clocks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open ArithmeticIntersections Arith Duration

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
    {y : ℕ → S.QuakeShape} {I : Type} (r : Station I l y)
    (A : Badges)

/-- From physical duration to price time. -/
def time (T : I → ℝ) (i : I) (b : Badge) :=
  T i / (r.micro i b).M^2

def minDuration (i : I) (H : ℝ) :=
  ∑ b ∈ A, max 0 ((r.micro i b).peak * H * (r.micro i b).M^2)

lemma long (W T : I → ℝ) (h : ∀ i, minDuration r A i (W i) ≤ T i) :
    Long r A W (time r T) := by
  intro i b hb
  apply (le_div_iff₀ (pow_pos (r.micro i b).M_pos 2)).mpr
  refine le_trans ?_ (h i)
  unfold minDuration
  exact (le_max_right ..).trans
    (Finset.single_le_sum
      (f := fun b => max 0 ((r.micro i b).peak * W i * (r.micro i b).M^2))
      (fun _ _ => le_max_left ..) hb)

variable [HaveSys] {B : Base} {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
    [LengthComplete B.R.G]


open EN

def studio (S : FieldSetup F) (f : Festival B P R) (p : Nat.Primes) : Lab S p where
  Ω := (B.prime p).Eval
  prob := (B.prime p).law
  gears := f.gears S.chassis
  tests r A := {
    minDuration := minDuration r A
    test i _ T :=
      let lattice := fun b a => choosePile 0 a (rectangle f r A (time r (fun _ => T)) i) b
      let evaluate := fun b a => (B.prime p).sections.rep (lattice b a)
      { total := fun b a e => gap (evaluate b a e) 0 / unit f r A i
        excess := fun b c u a e =>
          gap (shift (evaluate b a e) (-u)) (evaluate c a e) / unit f r A i }
  }

variable (f : Festival B P R) (bank : Bank) (s : Span I)

local notation "studioAssay" => Lab.assay (studio S f p) r A bank s

lemma studio_total (b a i e) :
    (studioAssay).total b a i e =
      length f r A (time r s.T) b a i e := rfl

lemma studio_gap (b c u a i e) :
    (studioAssay).gap b c u a i e =
      excess f r A (time r s.T) b c u a i e := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
