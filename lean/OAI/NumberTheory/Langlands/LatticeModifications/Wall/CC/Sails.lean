module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Polar
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WideDisk

/-!
# A double button display
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open AlgebraicGeometry.Langlands

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

open Sampling Duo

variable {f : Fan S} {e : Season f F} {T : Trait S} {N : Precision S}

open World

abbrev Ix (S : Shape R) := Index S S.Rung
abbrev Knob (S : Shape R) (F : FieldOver R.toGround) := Dial S F S.Rung

def ratio (e : Season f F) (z : Knob S F) : F.Vec S.Rung :=
  Classical.epsilon fun w => ∀ r, z (.inr r) = tick e r * w r

lemma ratio_ok {z : Knob S F} (hz : ∀ r, ‖z (.inr r)‖ ≤ ‖tick e r‖) :
    ∀ r, z (.inr r) = tick e r * ratio e z r := by
  choose w hw using fun r => ball_dvd (hz r)
  exact Classical.epsilon_spec (p:=fun w : F.Vec S.Rung => ∀ r, z (.inr r) = tick e r * w r) ⟨w,hw⟩

lemma tick_ne (h : e.Active T N) (r) : tick e r ≠ 0 := by
  rw [← norm_ne_zero_iff,norm_tick h]; exact Real.exp_ne_zero _

lemma ratio_eq (h : e.Active T N) {z : Knob S F} {w : F.Vec S.Rung}
    (hw : ∀ r, z (.inr r) = tick e r * w r) : ratio e z = w := by
  have hz r : ‖z (.inr r)‖ ≤ ‖tick e r‖ := by
    rw [hw,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (w r).2
  exact funext fun r => mul_left_cancel₀ (tick_ne h r)
    ((ratio_ok hz r).symm.trans (hw r))

variable (e) (x : e.C.Framed)

def foreground (z : Knob S F) := x.button (z ∘ Sum.inl)
def background (z : Knob S F) := (foreground e x z).button (z ∘ Sum.inr)

def sails : Display e.C S.Rung e.Pair where
  frame := foreground e x
  vec := ratio e
  site z := twice (foreground e x z).strings (background e x z).strings

def scene (z : Knob S F) := fanout e (foreground e x z) (ratio e z)

variable {e}

lemma scene_vec (z : Knob S F) : (scene e x z).vec = ratio e z := fanout_vec ..

lemma scene_site {z : Knob S F} (hz : ∀ r, ‖z (.inr r)‖ ≤ ‖tick e r‖) :
    (scene e x z).site = (sails e x).site z := by
  have hr : tick e * ratio e z = z ∘ Sum.inr := funext fun r => (ratio_ok hz r).symm
  rw [scene, Cradle.site, fanout_second, hr]; rfl

lemma duo_twice {C : Scene S F} (x x' y y' : C.Strings) (t) :
    twice x' y' ∈ C.duo.ball (twice x y) t ↔
      C.Near (.const t) x x' ∧ C.Near (.const t) y y' := by
  rw [duo_ball]
  exact ⟨fun h => ⟨h false,h true⟩, fun h b => by cases b; exact h.1; exact h.2⟩

lemma sails_dense (button : ButtonAPI) (h : e.Active T N)
    {s : ℝ} (hs : 0 < s) {y} (hy : y ∈ e.here)
    (hx : mate y false ∈ e.C.ball x.strings s) (t : ℝ) :
    ∃ z : Knob S F, (∀ r, ‖z (.inl r)‖ ≤ Real.exp (-s)) ∧
      (∀ r, ‖z (.inr r)‖ ≤ ‖tick e r‖) ∧ y ∈ e.C.duo.ball ((sails e x).site z) t := by
  obtain ⟨l,hl,lt⟩ := ((large_enough (gate e)).and (Filter.eventually_ge_atTop t)).exists
  obtain ⟨v,hv,vy⟩ := button.dense x (.const hs) hx l
  obtain ⟨w,hw,wy⟩ := button.dense (x.button v) (gate_native h)
    ((vy.symm.mono hl).trans hy) t
  refine ⟨Sum.elim v w,hv,fun r => by rw [norm_tick h]; exact hw r,duo_ball.mpr ?_⟩
  rintro (_|_)
  · exact vy.symm.mono (Depths.const_mono lt)
  · exact wy.symm

variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

lemma center {z : F.FlatVec (Ix S) A} (hz : ∀ i, ‖z i‖ < 1) :
    ∃ a : e.C.FlatArc A, ∀ p, foreground e x (z.atPt p) = a.eval p := by
  obtain ⟨a,ha⟩ := (FlatArc.const x).button (z ∘ Sum.inl) (fun i => hz _)
  exact ⟨a,fun p => by rw [ha,FlatArc.eval_const]; rfl⟩

lemma double {z : F.FlatVec (Ix S) A} (hz : ∀ i, ‖z i‖ < 1) :
    ∃ a : e.C.duo.FlatArc A, ∀ p, a.strings p = (sails e x).site (z.atPt p) := by
  obtain ⟨a,ha⟩ := center x hz
  obtain ⟨b,hb⟩ := a.button (z ∘ Sum.inr) (fun i => hz _)
  obtain ⟨c,hc⟩ := flat_twice a b
  exact ⟨c,fun p => by rw [hc,FlatArc.strings,FlatArc.strings,hb,← ha]; rfl⟩

lemma ratio_flat (h : e.Active T N) {z : F.FlatVec (Ix S) A}
    (hz : ∀ r, ‖z (.inr r)‖ ≤ ‖tick e r‖) :
    ∃ w : F.FlatVec S.Rung A,
      (∀ p, ratio e (z.atPt p) = w.atPt p) ∧
      (∀ r, ‖z (.inr r)‖ < ‖tick e r‖ → ‖w r‖ < 1) := by
  let a (r) := (tick e r : F.K)
  let v (r) := (a r)⁻¹ • (z (.inr r) : Ban F.K A)
  have ha (r) : 0 < ‖a r‖ := norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr (tick_ne h r))
  have vn (r) : ‖v r‖ = ‖z (.inr r)‖ / ‖a r‖ := by
    dsimp only [v]
    rw [norm_smul,norm_inv,div_eq_inv_mul]
    rfl
  let w : F.FlatVec S.Rung A := fun r =>
    ⟨v r,show ‖v r‖ ≤ 1 by rw [vn]; exact (div_le_one (ha _)).mpr (hz r)⟩
  refine ⟨w,fun p => ratio_eq h fun r => Subtype.ext ?_,
    fun r d => show ‖v r‖ < 1 by rw [vn]; exact (div_lt_one (ha _)).mpr d⟩
  change Ban.eval p _ = a r * Ban.eval p (v r)
  dsimp only [v]
  rw [map_smul,smul_eq_mul,mul_inv_cancel_left₀ (norm_pos_iff.mp (ha _))]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
