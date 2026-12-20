module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Bfold
public import OAI.NumberTheory.RankCircuits.LT.Base.Signal
public import OAI.NumberTheory.RankCircuits.LT.Amp.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Flight

open XL.Auto

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable (t : Flight F E)

/-- Parameters upstairs: characteristic polynomial of the cyclic product. -/
def castUp (x : GL2 (Ade E)) : Ade E × Ade E :=
  traceDet (bfold (GL2.map (Ade.map t.job)) t.d x)

/-- Parameters downstairs: characteristic polynomial. -/
def castDown (x : GL2 (Ade F)) : Ade E × Ade E :=
  traceDet (GL2.map (Ade.map t.i) x)

/-- Matching pushforwards by characteristic parameters. -/
def Matches (A : Amp (GL2 (Ade E))) (B : Amp (GL2 (Ade F))) : Prop :=
  A.push t.castUp = B.push t.castDown

@[fun_prop]
theorem continuous_castUp : Continuous t.castUp := by unfold castUp; fun_prop

@[fun_prop]
theorem continuous_castDown : Continuous t.castDown := by unfold castDown; fun_prop

theorem spin_period (x : Ade E) : (Ade.map t.job)^[t.d] x = x := by
  have step (n : ℕ) : (Ade.map t.job)^[n] x = Ade.map (t.σ ^ n).toRingHom x := by
    induction n with
    | zero =>
      rw [Function.iterate_zero_apply,pow_zero]
      ext
      simp
      rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,pow_succ']
      ext
      simp
      rfl
  rw [step, ← t.order, pow_orderOf_eq_one]
  simpa using (step 0).symm

theorem castUp_mul (x y : GL2 (Ade E)) :
    t.castUp (x*y) = t.castUp (y * GL2.map (Ade.map t.job) x) :=
  bfold_traceDet_mul _ t.spin_period ..

theorem castUp_fixed (x : GL2 (Ade E)) :
    Prod.map (Ade.map t.job) (Ade.map t.job) (t.castUp x) = t.castUp x :=
  bfold_traceDet_fixed _ t.spin_period _

theorem castDown_mul (x y : GL2 (Ade F)) :
    t.castDown (x*y) = t.castDown (y*x) := by
  simp only [castDown,map_mul]
  exact traceDet_mul ..

theorem castUp_scalar_mul (z : (Ade E)ˣ) (x : GL2 (Ade E)) :
    let b : Ade E := (bfold (Ade.mapU t.job) t.d z : (Ade E)ˣ)
    t.castUp (GL2.scalar z * x) = (b * (t.castUp x).1, b^2 * (t.castUp x).2) := by
  unfold castUp
  rw [bfold_scalar_mul, traceDet_scalar]
  rfl

theorem castDown_scalar_mul (z : (Ade F)ˣ) (x : GL2 (Ade F)) :
    let b := Ade.map t.i z
    t.castDown (GL2.scalar z * x) = (b * (t.castDown x).1, b^2 * (t.castDown x).2) := by
  unfold castDown
  rw [map_mul,GL2.map_scalar,traceDet_scalar]
  rfl

namespace Matches

variable {t}
  {A A' : Amp (GL2 (Ade E))} {B B' : Amp (GL2 (Ade F))}

theorem iff : t.Matches A B ↔ ∀ f, Continuous f →
    A (fun x => f (t.castUp x)) = B (fun x => f (t.castDown x)) := by
  constructor
  · intro h f hf
    rw [← Amp.push_apply _ t.continuous_castUp hf,
      ← Amp.push_apply _ t.continuous_castDown hf,
      (show _ = _ from h)]
  · intro h
    ext f hf
    rw [Amp.push_apply _ t.continuous_castUp hf,
      Amp.push_apply _ t.continuous_castDown hf]
    exact h f hf

theorem eval (h : t.Matches A B) {f} (hf : Continuous f) :
    A (fun x => f (t.castUp x)) = B (fun x => f (t.castDown x)) :=
  iff.mp h f hf

theorem zero (t : Flight F E) : t.Matches 0 0 := by simp [Matches]

theorem add (h : t.Matches A B) (h' : t.Matches A' B') :
    t.Matches (A+A') (B+B') := by
  unfold Matches at *
  rw [Amp.push_add,Amp.push_add,h,h']

theorem smul (c : ℂ) (h : t.Matches A B) : t.Matches (c • A) (c • B) := by
  unfold Matches at *
  rw [Amp.push_smul,Amp.push_smul,h]

theorem sub (h : t.Matches A B) (h' : t.Matches A' B') :
    t.Matches (A-A') (B-B') := by
  unfold Matches at *
  rw [Amp.push_sub,Amp.push_sub,h,h']

theorem one (t : Flight F E) : t.Matches 1 1 := by
  have up : t.castUp 1 = traceDet 1 := by
    rw [castUp,bfold_fixed (map_one _),one_pow]
  have dn : t.castDown 1 = traceDet 1 := by rw [castDown,map_one]
  change (Amp.point 1).push t.castUp = (Amp.point 1).push t.castDown
  rw [Amp.push_point t.continuous_castUp,Amp.push_point t.continuous_castDown,up,dn]

end Matches

end OAI.NumberTheory.RankCircuits.LT.Flight
