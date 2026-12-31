module

public import OAI.Optimization.Langlands.Thermal.SkyLimit
public import OAI.NumberTheory.Langlands.ScoreTensorGrid
public import OAI.NumberTheory.Langlands.ScoreAlgebra
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fresh probe extension
-/

@[expose] public noncomputable section

open MeasureTheory Topology
open Filter hiding map_sup map_inf map_top map_bot
open scoped BigOperators
universe u

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands

variable {C : Climate}

theorem mass_tensor {L M N : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M] [CompleteLattice N] [Ranked N] [CutOK N]
    (p : IndepPair L M N) {a : ℝ} (ha : a ≠ 0) (X : Score L) (Y : Score M) (x : L) (y : M) :
    mass a (p.tensor X Y) (p.rect x y) = mass a X x * mass a Y y := by
  have f := X.realizes_fst (Score.ind x)
  have g := Y.realizes_fst (Score.ind y)
  have h := X.realizes_snd (Score.ind x)
  have j := Y.realizes_snd (Score.ind y)
  have s := h.event_ge 1
  have t := j.event_ge 1
  suffices mass a (p.tensor X Y) ((p.tensorGrid _ _).cut (_ ×ˢ _)) =
      mass a X ((X.pairGrid (Score.ind x)).cut _) *
      mass a Y ((Y.pairGrid (Score.ind y)).cut _) from by
    rw [p.cut_tensorGrid_prod _ _ s t, h.cut_ge, j.cut_ge] at this
    simpa [(zero_lt_one (α := ℝ)).not_ge] using this
  rw [grid_mass (f.tensor p g) (s.prod t) ha, grid_mass f s ha, grid_mass g t ha,
    p.law_tensorGrid, ← setIntegral_prod_mul]
  simp only [mul_add, Real.exp_add]

structure Fresh (P : Probe.{u} C) (A B : Weather.{u} C) where
  η : ℝ
  pos : 0 < η
  play (n) : Play P η (δ n ^ 3) (A.seq n) (B.seq n)

namespace Fresh

variable {P : Probe.{u} C} {A B : Weather.{u} C} (H : Fresh P A B)

abbrev e (n) : IndepPair (A.L n) P.L (B.L n) := (H.play n).e

theorem legs (n l) : (B.F n).X l = (H.e n).tensor ((A.F n).X l) 0 := by
  unfold Weather.F
  rw [(H.play n).blank]
  simp [Legs.tensor, Legs.scale, e]

theorem rect_mass (n l x y) :
    (B.F n).μ l ((H.e n).rect x y) = (A.F n).μ l x * rk y := by
  rw [Legs.μ, Legs.μ, H.legs, mass_tensor _ (C.a_ne _),
    show (0 : Score P.L) = Score.constant 0 from rfl, mass_constant (C.a_ne _)]
  simp

theorem rect_gap (n x y) :
    (B.F n).gap ((H.e n).rect x y) = (A.F n).gap x * rk y := by
  simp only [Legs.gap, Legs.out, rect_mass, sub_mul, Finset.expect_mul]

theorem left_gap (n x) : (B.F n).gap ((H.e n).left x) = (A.F n).gap x := by
  simpa [P.norm] using H.rect_gap n x ⊤

theorem right_gap (n y) :
    (B.F n).gap ((H.e n).right y) = (A.F n).gap ⊤ * rk y := by
  simpa using H.rect_gap n ⊤ y

def leftRep (x : A.Rep) : B.Rep := ⟨fun n => (H.e n).left (x.val n), by
  refine tendsto_nhds_unique (B.lim_gap _) ?_
  simp only [left_gap]
  exact A.lim_zero x⟩

def rightRep (y : P.L) : B.Rep := ⟨fun n => (H.e n).right y, by
  refine tendsto_nhds_unique (B.lim_gap _) ?_
  simp only [right_gap]
  have h := (A.lim_zero ⊤).mul_const (rk y)
  rw [zero_mul] at h
  exact h⟩

def lraw : BoundedLatticeHom A.Rep B.Cut where
  toFun x := B.cls (H.leftRep x)
  map_sup' _ _ := congrArg B.cls (Subtype.ext (funext fun n => map_sup (H.e n).left ..))
  map_inf' _ _ := congrArg B.cls (Subtype.ext (funext fun n => map_inf (H.e n).left ..))
  map_top' := congrArg B.cls (Subtype.ext (funext fun n => map_top (H.e n).left))
  map_bot' := congrArg B.cls (Subtype.ext (funext fun n => map_bot (H.e n).left))

def rraw : BoundedLatticeHom P.L B.Cut where
  toFun y := B.cls (H.rightRep y)
  map_sup' _ _ := congrArg B.cls (Subtype.ext (funext fun n => map_sup (H.e n).right ..))
  map_inf' _ _ := congrArg B.cls (Subtype.ext (funext fun n => map_inf (H.e n).right ..))
  map_top' := congrArg B.cls (Subtype.ext (funext fun n => map_top (H.e n).right))
  map_bot' := congrArg B.cls (Subtype.ext (funext fun n => map_bot (H.e n).right))

theorem raw_rect (l x y) :
    B.ν l (H.lraw x ⊓ H.rraw y) = A.ν l (A.cls x) * rk y :=
  tendsto_nhds_unique (B.lim_ν l (H.leftRep x ⊓ H.rightRep y))
    (((A.lim_ν l x).mul_const (rk y)).congr fun n => (H.rect_mass n l (x.val n) y).symm)

theorem raw_ranks (x y) :
    rk (H.lraw x ⊓ H.rraw y) = rk (A.cls x) * rk y :=
  (B.lens.root _).symm.trans ((H.raw_rect none x y).trans
    (congrArg (· * rk y) (A.lens.root _)))

theorem raw_rk (x) : rk (H.lraw x) = rk (A.cls x) := by
  simpa [P.norm] using H.raw_ranks x ⊤

theorem read_cls (x) : A.read H.lraw (A.cls x) = H.lraw x :=
  A.read_cls _ (fun _ _ h g => eq_of_le_of_rk_ge (OrderHomClass.monotone H.lraw h)
    (by rw [raw_rk, raw_rk, g])) x

def left : RankHom A.Cut B.Cut where
  scale := 1
  scale_nonneg := zero_le_one
  toFun := A.read H.lraw
  map_sup' x y := by
    obtain ⟨_, rfl⟩ := A.onto x
    obtain ⟨_, rfl⟩ := A.onto y
    rw [← A.cls_sup, H.read_cls, H.read_cls, H.read_cls, map_sup]
  map_inf' x y := by
    obtain ⟨_, rfl⟩ := A.onto x
    obtain ⟨_, rfl⟩ := A.onto y
    rw [← A.cls_inf, H.read_cls, H.read_cls, H.read_cls, map_inf]
  map_top' := (H.read_cls ⊤).trans (map_top H.lraw)
  map_bot' := (H.read_cls ⊥).trans (map_bot H.lraw)
  rk_apply' x := by
    obtain ⟨_, rfl⟩ := A.onto x
    rw [H.read_cls, raw_rk, one_mul]

def right : RankHom P.L B.Cut where
  scale := 1
  scale_nonneg := zero_le_one
  toBoundedLatticeHom := H.rraw
  rk_apply' y := by
    have h := H.raw_ranks ⊤ y
    have z : rk (⊤ : A.Cut) = 1 := A.lens.norm
    rw [map_top, top_inf_eq, A.cls_top, z] at h
    exact h

theorem rect (l x y) :
    B.ν l (H.left x ⊓ H.right y) = A.ν l x * rk y := by
  obtain ⟨u, rfl⟩ := A.onto x
  have e : H.left (A.cls u) = H.lraw u := H.read_cls u
  rw [e]
  exact H.raw_rect ..

theorem right_ν (l y) : B.ν l (H.right y) = A.ν l ⊤ * rk y := by
  simpa using H.rect l ⊤ y

include H in
theorem total (l) : B.ν l ⊤ = A.ν l ⊤ := by
  simpa [P.norm] using H.right_ν l ⊤

theorem free (y) : B.charge (H.right y) = 0 := by
  have t : Tendsto (fun n => B.tax n ((H.e n).right y)) sky (𝓝 0) := by
    unfold Weather.tax
    simp_rw [H.right_gap, mul_div_right_comm _ (rk y)]
    simpa using (A.lim_gap_top_div.mul_const (rk y)).neg
  have h : B.taste B.tax (H.rightRep y) = ↑(0:ℝ) :=
    tendsto_nhds_unique (B.lim_taste ..) (EReal.tendsto_coe.mpr t)
  rw [EReal.coe_zero] at h
  refine le_antisymm ?_ (B.charge_nonneg _)
  rw [Weather.charge, ← neg_zero, EReal.neg_le_neg_iff]
  exact h.symm.trans_le (B.taste_le ..)

end Fresh
end OAI.Optimization.Langlands.Thermal
