module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Cadence
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Duo
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.PatternEq
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Damp
import OAI.NumberTheory.Langlands.EN.CapBasic

/-! Install a pair of pins from a lift/pair of references. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open EN Passive

variable {R : Arith} [Ambient R] [HaveSys]
    {N : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky finiteKit R} (G : GLift N)

/-- The unit-scale local print as a poster. -/
def poster (v : R.Place) : Poster v.system (G.regs 1) (N.loc v) where
  showAt := (G.loc 1 v).app
  iso A := by
    rw [isometry_iff_dist_eq]
    intro x y
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [(G.loc 1 v).dist_sq, show (1 : PosReal).val = 1 from rfl, one_mul]
  zero := (G.loc 1 v).map_zero
  gate := (G.loc 1 v).map_push
  pair := (G.loc 1 v).map_tens

variable (p : Bool → R.Place)
    {K : GField} {I : Type} [Finite I] (r : Recipe K.G I)

/-- Install the pair (sensor, fresh). -/
def pins (q : Family (N.loc (p false))) (T : ℝ) (i : Bool) :
    Pin (p i) (G.regs 1) r.stock where
  hot := G.loc 1 (p i) (octave (N.world p) q T (hub r) i)

variable {q : Family (N.loc (p false))} {T : ℝ}
variable {P ℓ m : ℕ} (ok : FamilyOK P ℓ m T q) (hl : Live r ℓ m)
include ok hl

theorem pins_latch (i : Bool) :
    (p i).system.act ((G.regs 1).iso r.latch) (pins G p r q T i).double =
      (pins G p r q T i).double := by
  refine Poster.latch r (poster G (p i)) (octave (N.world p) q T (hub r) i) ?_ _ rfl
  cases i
  · exact ok.emits hl.kill
  · exact emits_anchor (N.loc (p true)) (hub r) le_rfl

theorem pins_quiet [G.Sound] (hc : G.weather.Valid)
    (l : Halo (p false)) (d : Drum R K) (pos : 0 ≤ r.theta) :
    d.Quiet (G.regs 1).valid_mount r G.weather
      (d.bell l (pins G p r q T false).hot) := by
  have cp := ok.caps hl.kill
  let Γ := N.loc (p false)
  let X := hub r
  refine d.quiet (G.regs 1).valid_mount l (poster G (p false)) r hc pos (q X) ?_ ?_ ?_ ?_ ?_
  · exact (G.loc 1 _).centered _
  · simpa using cp.low.emit
  · intro t ht
    simpa using emits_anchor Γ X ht
  · exact ⟨_, cp.le, cp.high.emit⟩
  · intro i g
    let f : X.Hom (tip r i) := ⟨far r i g, trivial⟩
    have xs := cp.low.emit.trans (g := f) (emit_anchor Γ (tip r i) _ le_rfl)
    simp at xs
    exact xs

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
