module

public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.Stratum
public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.Calibrate
public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.Rig
import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal.Crust

/-!
# One calibrated table entry
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly

open _root_.CategoryTheory AG Space Wall QC
open Link
variable {R : Roster} {S : Shape R} {A : R.Alg}
variable {O : Layer S} {f : Fan S} (w : f.Wrap) (h : (1 : ℕ∞) ≤ O.level)

local notation "X" => w.sailModel O h
variable {B I : Type} [LinearOrder I]
    (l : Lace (w.sailModel O h).special.gd B I)

variable {w h}

structure Tile (b : B) (i : I) (g : S.Panel → ℝ) where
  rate : ℝ
  live : Live rate
  n : S.Panel → ℕ
  d : ℕ
  P : Form O.space (Pins S)
  slope (j) : rate * n j = g j
  num : rate * d = (l.stamp b i).rate
  ok : Realizes (seat w h (l.band i)) (plate w h (l.band i))
    (l.stamp b i).line.val (l.stamp b i).sec n d P

lemma tiled [ProperDescent R.k] [ChartedAPI R.k]
    (affine : IsAffine O.space) (season : (X).Season S.sailDim)
    (valid : l.Valid) (b : B) (i : I)
    {p g} (bill : l.horiz b = w.billS O h p g) (live : ∀ j, Live (g j)) :
    Nonempty (Tile l b i g) := by
  have nb : Live (l.stamp b i).rate := ⟨(valid.valid b i).pos, (valid.valid b i).rat⟩
  obtain ⟨ρ,n,d,P,c,s,u,hP⟩ :=
    calibrate (seat w h (l.band i)) (plate w h _) R.p affine
      (plate_closed w h _ season (valid.closed _)) (seat_seen w h _ season)
      (l.stamp b i).line.val (l.stamp b i).sec _ _ live nb (by
    have e := valid.cls b i
    rw [bill] at e
    have e' := congrArg (RealCoeff.map (EPic.forget _)) e
    rw [Notch.cls, map_smul, EPicR.cls, RealCoeff.map_of, EPic.forget_cls] at e'
    exact e'.trans (naked w h (l.band i) p g))
  exact ⟨⟨ρ,c,n,d,P,s,u,hP⟩⟩

namespace Tile
variable {l} {b : B} {i : I} {g} (t : Tile l b i g)

def value (x : (X).space A) (e : Harness ((w.sailView O h).app x)) :=
  read t.P ((X).map.app x) (teeth e)

omit [LinearOrder I] in
private lemma priced_aux [IsDomain A]
    (y : zone w h (l.band i) A) (x : (X).space A)
    (e : Harness ((w.sailView O h).app x)) (eq : (sailPoint w h _).app y = x)
    (a : (l.stamp b i).line.val.Frame y) :
    ∃ u : Aˣ, t.value x e = u * a.coeff ((l.stamp b i).sec.eval y) ^ t.d := by
  subst x
  exact t.ok.value y (fun j => ⟨(e.e j).coeffL⟩) a

variable (valid : l.Valid) (V : ValEnv R.k) (x : (w.sailModel O h).space V.R)
    (e : Harness ((w.sailView O h).app x))
include valid

lemma priced (y : zone w h (l.band i) V.R)
    (eq : (sailPoint w h _).app y = x)
    (hx : point (((X).special.space.red (l.band i)).ι.app y) ⊥ ∈ l.stratum i) :
    t.value x e ≠ 0 ∧
      t.rate * V.val (V.ι (t.value x e)) = (l.stamp b i).price V y := by
  obtain ⟨a⟩ := Line.Frame.nonempty (l.stamp b i).line.val y
  obtain ⟨u,eu⟩ := t.priced_aux y x e eq a
  have nz : a.coeff ((l.stamp b i).sec.eval y) ≠ 0 := by
    apply Notch.coeff_ne_zero
    erw [valid.nonvanishing, Set.mem_preimage, ptMap_point]
    exact hx
  rw [eu]
  refine ⟨mul_ne_zero u.ne_zero (pow_ne_zero _ nz), ?_⟩
  rw [V.ι_mul, V.val_mul (V.ι_eq_zero.not.mpr u.ne_zero)
    (V.ι_eq_zero.not.mpr (pow_ne_zero _ nz)), V.val_isUnit u.isUnit,
    zero_add, Meal.value_pow _ _ nz, ← mul_assoc, t.num]
  exact (Notch.price_eq _ V y a).symm

lemma expired (j : I) (y : zone w h (l.band j) V.R)
    (eq : (sailPoint w h _).app y = x)
    (hx : point (((X).special.space.red (l.band j)).ι.app y) ⊥ ∈ l.stratum j)
    (lt : i < j) :
    t.value x e = 0 := by
  let o := ((X).special.space.red (l.band j)).ι.app y
  have mem : point o ⊥ ∈ l.band i := valid.mono lt.le hx.1
  let z : ((X).special.space.red (l.band i)).space V.R := ⟨o, Tine.mem_red (valid.closed _) V _ mem⟩
  obtain ⟨a⟩ := Line.Frame.nonempty (l.stamp b i).line.val z
  obtain ⟨_,eu⟩ := t.priced_aux z x e eq a
  have vanish : point z ⊥ ∉ (l.stamp b i).sec.nonvanishing := by
    rw [valid.nonvanishing, Set.mem_preimage, ptMap_point]
    exact fun bad => bad.2 j lt hx.1
  rw [QC.Sec.point_mem_nonvanishing_frame _ a, not_not] at vanish
  change a.coeff ((l.stamp b i).sec.eval z) = 0 at vanish
  erw [eu, vanish, zero_pow t.ok.pow.ne', mul_zero]

end Tile

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly
