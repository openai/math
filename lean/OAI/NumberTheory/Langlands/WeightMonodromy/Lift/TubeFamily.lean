module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Tilt
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Frob
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Family.FamilyTilt
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Twist

/-!
# Approximating tilt twists on the tube

Also compatibility with crossings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open Filter Polynomial Tube

variable {p : ℕ} [Fact p.Prime]

lemma Tube.flat_cross {h} (hh : 1 < h) (g : inertia p) :
    (cross hh g).flat = Tilt.galois (g : Gp p) := by
  apply IsFractionRing.ringHom_ext (A := OF p)
  intro x
  let y := cross hh g
  let a : OF p := ⟨y.flat x, (y.norm_flat _).trans_le x.prop⟩
  let b : OF p := ⟨(g : Gp p) • (x : Flat p), (Tilt.norm_smul_galois ..).trans_le x.prop⟩
  suffices a = b from congrArg Subtype.val this
  apply Thick.coord_ext
  intro n
  apply Thick.red_eq.mpr
  exact ((y.rep_flat x.prop n).dist_le (cross_rep _ _ _)).trans
    ((radius_strictAnti p).antitone hh.le)

lemma Tube.dist_flat_pFlat (y : Tube p) :
    dist (y.flat (Tilt.pFlat p)).sharp p ≤ radius p y.h := by
  let c : Flat p := Tilt.pFlat p
  have e : c.val 0 = p := Tilt.sharp_pFlat p
  have hc := y.rep_flat (Tilt.pFlat p).prop 0
  have hp : y.Rep p p :=
    (show (p : Cp p) = ((p : O p) : Cp p) from
      (map_natCast (integers (Cp p)).subtype p).symm).symm ▸
      (rep_iff.mpr (by rw [map_natCast, map_natCast]))
  rw [show (p : O p) = ⟨c.val 0, val_le (Tilt.pFlat p).prop _⟩ from
    Subtype.ext ((map_natCast (integers (Cp p)).subtype p).trans e.symm)] at hp
  exact hc.dist_le hp

instance : Nonempty (Tube p) := ⟨cross (h := 2) (by decide) 1⟩

/-- Algebra of approximable functions. -/
def tube (p : ℕ) [Fact p.Prime] (c : ℕ) : Family p (Tube p) where
  sub := {
    carrier := {f | Approx c f}
    zero_mem' := approx_const 0
    one_mem' := approx_const 1
    add_mem' := Approx.add
    mul_mem' := Approx.mul
    neg_mem' := Approx.neg
  }
  const_q _ := approx_const _
  bounded _ := Approx.bounded
  closed _ := approx_of_uniform

variable {c : ℕ}

instance : (tube p c).Full where
  const_mem := approx_const

/-- A map changing shallow points to force a depth bound. -/
def deepen (c : ℕ) (y : Tube p) : Tube p :=
  if c ≤ y.h then y else cross (h := c + 2) (by omega) 1

lemma deepen_eq (y : Tube p) (hy : c ≤ y.h) : deepen c y = y := ite_eq_left hy

lemma deepen_deep (c : ℕ) (y : Tube p) : c ≤ (deepen c y).h := by
  unfold deepen
  split
  · assumption
  · exact Nat.le_add_right ..

lemma Approx.deepen {f : Tube p → Cp p} (hf : Approx c f) :
    Approx c (fun y => f (deepen c y)) := by
  obtain ⟨A, hA⟩ := hf.bounded
  refine ⟨⟨A, fun _ => hA _⟩, fun ε he => ?_⟩
  filter_upwards [hf.approx ε he] with m ⟨P, hP⟩
  refine ⟨P, fun y hy => ?_⟩
  rw [deepen_eq _ hy]
  exact hP y hy

/-- The associated twist. -/
def Tube.twist (y : Tube p) : Twist p :=
  ⟨y.flat, y.norm_flat⟩

lemma Tube.width (y : Tube p) : y.twist.width ≤ radius p y.h := by
  let ε := (Tilt.eps p).val
  have e : ε.val 0 = 1 := Tilt.sharp_eps p
  have h := y.rep_flat (Tilt.eps p).prop 0
  rw [show (⟨_, val_le (Tilt.eps p).prop 0⟩ : O p) = 1 from Subtype.ext e] at h
  have ho : y.Rep 1 1 := rep_iff.mpr (by rw [map_one, map_one])
  rw [Twist.width, ← dist_eq_norm]
  exact h.dist_le ho

lemma Tube.twist_cross {h} (hh : 1 < h) (g : inertia p) :
    (cross hh g).twist = Twist.gal (g : Gp p) :=
  Twist.ext (DFunLike.congr_fun (flat_cross hh g))

variable [LocalInput p]

private lemma approx_twist (x : Flat p) (hx : ‖x‖ ≤ 1) :
    Approx c fun y => (y.flat x).sharp := by
  apply approx_by_frob
  · intro y
    rw [Tilt.norm_sharp, norm_flat]; exact hx
  intro n
  let a : O p := ⟨_, val_le hx n⟩
  filter_upwards [poly_rep a 1] with m ⟨P, _, h⟩
  refine ⟨P.map (base p).subtype, fun y _ v hv => ?_⟩
  have h' := y.rep_flat hx n
  refine ⟨_, h'.norm_le, ?_, ?_⟩
  · simpa only [zero_add] using! (Tilt.val_pow_p_pow (y.flat x) n 0).symm
  rw [eval_map_subtype]
  exact h y y.deep.le _ h' v hv

lemma flatGood_tube : (tube p c).FlatGood fun y => (deepen c y).twist.hom := by
  apply Family.flatGood_of_integral _ (radius p 2) (radius_lt p (by decide))
  · intro y
    rw [← dist_eq_norm]
    exact (dist_flat_pFlat _).trans ((radius_strictAnti p).antitone (deepen c y).deep)
  · intro x hx
    exact Approx.deepen (approx_twist x hx)

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
