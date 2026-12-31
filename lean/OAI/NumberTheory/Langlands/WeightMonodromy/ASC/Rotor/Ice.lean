module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Glow
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Lining
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder
import OAI.NumberTheory.Langlands.ScoreTensorGrid

/-! The negative-temperature surcharge via generic pairing. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
variable {R : Arith} [Ambient R] [LMS.CompletionTheory.{0}]
    {S : Static} {M : Mount S R} (h : M.Valid)
    {A B : Alphabet} {v : R.Place} (σ : R.generic.Solar v.system)

/-- Reading a static score as a local direction. -/
def ice (x : S.Flag A) := σ ((M.r.row A).ofScore (send h x))

private theorem ice_gate (f : A.Gate B) (x : S.Flag A) :
    route M.r f.port (ice h σ x) = ice h σ (S.run f.port x) := by
  rw [route_gate, ice, ← σ.map_act]
  unfold ice
  congr 1
  apply (M.r.row B).toScore.injective
  rw [Row.toScore_ofScore]
  apply Score2.toScore_injective
  rw [Row.toScore_act, Row.toScore_ofScore]
  ext t
  rw [ge_send, Rack.ge_run, h.push, M.r.pass_gate]
  rfl

private theorem ice_left (B) (x : S.Flag A) :
    route M.r (.left A B) (ice h σ x) = ice h σ (S.run (.left A B) x) := by
  rw [route_left, ice, ← σ.map_zero, ← σ.map_mul, ← σ.map_act]
  unfold ice
  congr 1
  apply (M.r.row _).toScore.injective
  apply Score2.toScore_injective
  rw [Row.toScore_act, Row.toScore_mul, Row.toScore_ofScore, Row.toScore_zero]
  suffices (M.r.mulIso A B).bdlGen.score ((Sb.pair _ _).tensor (send h x).toScore 0) =
    (send h (S.run (.left A B) x)).toScore from this
  rw [IndepPair.tensor_zero]
  ext t
  rw [ge_send, Rack.ge_run, h.push, M.r.pass_left, Sb.tensor_top]
  rfl

theorem ice_route (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x : S.Flag A) :
    route M.r p (ice h σ x) = ice h σ (S.run p x) := by
  obtain ⟨_, _, rfl⟩ := p.exists_gate
  rw [route_trans, ice_left, ice_gate, Rack.run_trans]

private theorem ice_echo (X : Row R.B) (x : S.Flag A) :
    echo M.r X (ice h σ x) =
      σ ((cabin M.r X A).ofScore (Score2.tensor (0 : Score2 X.bdl.Cut) (send h x))) := by
  unfold cabin
  rw [Row.ofScore_mul, σ.map_mul, Row.ofScore_zero, σ.map_zero]
  rfl

variable {σ}
variable (pair : ∀ {X} (x y : R.generic X), pairing x y ≤ σ.J x (σ y))
    {l : Halo v} (glow : Glow σ l)
include pair glow

omit h in
private theorem ice_bound (X : Row R.B) (u : X.bdl.Cut) (x : Score2 X.bdl.Cut) :
    (Score.ind u).pair x.toScore ≤ l.value X u (σ (X.ofScore x)) := by
  rw [glow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pair ..) X.dim_pos.le)
  rw [← Row.pairing_toScore, Row.toScore_ofScore, Row.toScore_ofScore, Score2.pairing_eq]
  exact le_refl _

theorem ice_keeps {K : GField} (C : Climate S) (d : Drum R K) (t : ℝ) :
    d.KeepsCold h C t (d.bell l (ice h σ (C.thermal A t))) := by
  intro E f u
  simp only [Drum.bell]
  rw [ice_route, Halo.fee, ice_echo]
  refine le_trans ?_ (ice_bound pair glow ..)
  rw [← IndepPair.zero_tensor]
  exact le_refl _

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
