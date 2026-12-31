module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Prelude

/-!
# Display matrices with integral entries varying in time and marker

We put them in a product ring (`Tincture`) before evaluating. In particular:
action at a face, power at a shift.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run

open Matrix OpMat

variable (r : Run) (M : ℕ → Type) (b : Bool)

/-- Adjoin constant. -/
def constant : (r.P.sheet b).O →+* r.Tincture M b where
  toFun x := fun _ _ => x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- At one time and marker. -/
def sip (i) (a : M i) : r.Tincture M b →+* (r.P.sheet b).O where
  toFun x := x i a
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Frobenius power, projected, shift attached to a tag. -/
def hop (k : r.C.Tags) : BoxMat r.C.d (r.Tincture M b) :=
  of fun u v i _ => (r.P.sheet b).power (r.shift i k) u v

theorem sip_hop (i a k) :
    (r.sip M b i a).mapMatrix (r.hop M b k) = (r.P.sheet b).power (r.shift i k) := rfl

theorem hop_zero :
    r.hop M b 0 = (r.constant M b).mapMatrix
      ((r.P.sheet b).power 0) := by
  ext1 u v
  funext i a
  exact congrArg (fun j => (r.P.sheet b).power j u v) (r.c.shift_zero _)

theorem hop_early (k : Fin r.C.m) :
    r.hop M b k.castSucc = (r.constant M b).mapMatrix
      ((r.P.sheet b).power k.val) := by
  ext1 u v
  funext i a
  have h : r.shift i k.castSucc = k.val := by simp [shift, Challenge.shift]
  exact congrArg (fun j => (r.P.sheet b).power j u v) h

theorem hop_rank (hr : r.c.rank = true) (k : r.C.Tags) :
    r.hop M b k = (r.constant M b).mapMatrix
      ((r.P.sheet b).power k.val) := by
  refine Fin.lastCases ?_ (r.hop_early M b) k
  ext1 u v
  funext i a
  have h : r.shift i (Fin.last r.C.m) = r.c.m := by
    simp [shift, Challenge.shift, Challenge.late, hr]
  exact congrArg (fun j => (r.P.sheet b).power j u v) h

theorem sip_constant {I : Type*} [Fintype I] [DecidableEq I]
    (x : Matrix I I (r.P.sheet b).O) (i a) :
    (r.sip M b i a).mapMatrix ((r.constant M b).mapMatrix x) = x := rfl

theorem sip_ext {I : Type*} [Fintype I] [DecidableEq I]
    {x y : Matrix I I (r.Tincture M b)}
    (h : ∀ i a, (r.sip M b i a).mapMatrix x = (r.sip M b i a).mapMatrix y) :
    x = y := by
  ext1 u v
  funext i a
  exact congrArg (fun Z => Z u v) (h i a)

variable {M}

/-- Action matrix at a face. -/
def acting (g : r.Face M) : BoxMat r.C.d (r.Tincture M b) :=
  of fun u v i a => (r.P.sheet b).A (g i a) u v

/-- Action-basis profile for a mask at a face. -/
def pose (g : r.Face M) : r.C.Ax → r.Tincture M b :=
  fun k i a => (r.P.sheet b).a (g i a) k

theorem sip_acting (g : r.Face M) (i a) :
    (r.sip M b i a).mapMatrix (r.acting b g) = (r.P.sheet b).A (g i a) := rfl

theorem acting_mul (g h : r.Face M) :
    r.acting b (g*h) = r.acting b g * r.acting b h := by
  refine r.sip_ext M b fun i a => ?_
  rw [map_mul, sip_acting, sip_acting, sip_acting, Pi.mul_apply, Pi.mul_apply, map_mul]

theorem acting_one : r.acting b (1 : r.Face M) = 1 := by
  refine r.sip_ext M b fun i a => ?_
  rw [map_one, sip_acting, Pi.one_apply, Pi.one_apply, map_one]

theorem acting_unit (g : r.Face M) :
    IsUnit (r.acting b g) :=
  ⟨⟨r.acting b g, r.acting b g⁻¹, by rw [← acting_mul, mul_inv_cancel, acting_one],
    by rw [← acting_mul, inv_mul_cancel, acting_one]⟩, rfl⟩

theorem acting_flat (g : r.Face M) :
    flat (r.acting b g) =
      (r.constant M b).mapMatrix (r.P.sheet b).V * asCol (r.pose b g) := by
  ext1 k j
  funext i a
  rw [mul_apply, Finset.sum_apply, Finset.sum_apply]
  exact (congrFun ((r.P.sheet b).V_mul_a (g i a)) k).symm

theorem acting_onset (g : r.Face M) :
    (r.constant M b).mapMatrix (r.P.sheet b).J * flat (r.acting b g) =
      asCol (fun k i a => (r.P.sheet b).Y (g i a) k) := by
  ext1 k j
  funext i a
  rw [mul_apply, Finset.sum_apply, Finset.sum_apply]
  rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run
