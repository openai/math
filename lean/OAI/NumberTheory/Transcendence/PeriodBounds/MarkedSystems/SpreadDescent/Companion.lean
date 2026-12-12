module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.DescentCriterion
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.MatchingFibers
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Panels

/-!
# Gauge companions

A way of testing invariants for several realizations simultaneously.
The condition ties a marked system to a *single* Gauge system,
e.g. cell cohomology at the generic point. Specifically it deals
with matching slots and accordingly with transport of subobjects;
doesn't demand agreement of all data.

Includes interface `HodgeCompanions` for geometric systems.

Uses/adapts earlier work throughout, like Letters.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open AlgebraicGeometry Matrix Groups Arith.Local GeometricFamilies

variable {H J : Hall} {p : ℕ} [Fact p.Prime]
  {K : Type} [Field K] {x : K →+* ℂ}
  {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

def HodgeSystem.Companion (X : HodgeSystem p H n) (s : H.Mark) (G : GSys x n) : Prop :=
  ∀ t σ c, GLink σ G (X.fiber t) (X.wind s t σ c)

def Panel.Companion (X : Panel p H n) (s : H.Mark) (G : GSys x n) : Prop :=
  ∀ t σ c, GLinkAt σ G (X.fiber t) (X.wind s t σ c) (X.P t * (twist σ (X.P s))⁻¹)

/-- Companions via a fiber with pullback markings.
Also companions for all Tate powers. -/
class HodgeCompanions : Prop where
  rail {p : ℕ} [Fact p.Prime] {H : Hall}
      {n : Type} [DecidableEq n] [Fintype n]
      {X : Cell (SchFT H.A)} {i : ℤ} {m : Marking H n X i}
      {Z : HodgeSystem p H n} (hZ : m.DefinesRail Z)
      {K : Type} [Field K] [IsAlgClosed K] {x : K →+* ℂ}
      {f : H.A →+* K} {Y : Cell (SchFT K)} {u : Cell.Along Y X (Sp.map f)}
      (hu : u.IsCart)
      {s : H.Mark} (e : (Sp.map f).pt (Sp.pt x) = H.seat (H.loc s))
      (b : Y.BBasis x i n) (hb : ∀ j, u.pullB ℚ i e (m.b s j) = b j) :
    Z.Companion s (Y.gsys x i b)
  panel {p : ℕ} [Fact p.Prime] {H : Hall}
      {n : Type} [DecidableEq n] [Fintype n]
      {X : Cell (SchFT H.A)} {i : ℤ} {m : Marking H n X i}
      {Z : Panel p H n} {d} (hZ : m.DefinesPeriodFrame d Z)
      {K : Type} [Field K] [IsAlgClosed K] {x : K →+* ℂ}
      {f : H.A →+* K} {Y : Cell (SchFT K)} {u : Cell.Along Y X (Sp.map f)}
      (hu : u.IsCart)
      {s : H.Mark} (e : (Sp.map f).pt (Sp.pt x) = H.seat (H.loc s))
      (b : Y.BBasis x i n) (hb : ∀ j, u.pullB ℚ i e (m.b s j) = b j) :
    Z.Companion s (Y.gsys x i b)
  tate (p : ℕ) [Fact p.Prime] {H : Hall}
      {K : Type} [Field K] [IsAlgClosed K] {x : K →+* ℂ}
      {f : H.A →+* K} {s : H.Mark} (e : (Sp.map f).pt (Sp.pt x) = H.seat (H.loc s))
      (i : ℤ) :
    (Panel.tate p H i).Companion s ((GSys.tate x).linePow i)

variable {G : GSys x n} {L : GSys x m} {s : H.Mark}

lemma Panel.Companion.rail {X : Panel p H n} (h : X.Companion s G) :
    X.toHodgeSystem.Companion s G :=
  fun _ _ _ => ⟨_, h ..⟩

lemma ArithmeticSystem.pull_wind (X : ArithmeticSystem p H n) (f : Pass J H) (s t : J.Mark) (σ : GalC)
    (c : ∀ a, σ (J.loc s a) = J.loc t a) :
    (X.pull f).wind s t σ c =
      X.wind (f.lift s) (f.lift t) σ (fun a => by
        rw [f.loc_lift, f.loc_lift]
        exact c _) := by
  erw [wind, pull_tr, Pass.sendLift, f.send_via]
  rfl

namespace HodgeSystem.Companion

variable {X : HodgeSystem p H n} {Y : HodgeSystem p H m}

lemma pull (h : X.Companion s G) (f : Pass J H) {s' : J.Mark} (e : f.lift s' = s) :
    (X.pull f).Companion s' G := by
  subst s
  intro t σ c
  rw [pull_toArithmeticSystem, pull_fiber, ArithmeticSystem.pull_wind]
  exact h ..

lemma tensor (h : X.Companion s G) (h' : Y.Companion s L) :
    (X.tensor Y).Companion s (G.tens L) := by
  intro t σ c
  rw [tensor_fiber, tensor_toArithmeticSystem, ArithmeticSystem.wind, ArithmeticSystem.tensor_tr]
  exact (h t σ c).tens (h' t σ c)

lemma sum (h : X.Companion s G) (h' : Y.Companion s L) :
    (X.sum Y).Companion s (G.sum L) := by
  intro t σ c
  rw [sum_fiber, sum_toRod, ArithmeticSystem.wind, ArithmeticSystem.sum_tr]
  exact (h t σ c).sum (h' t σ c)

lemma dual (h : X.Companion s G) :
    X.dual.Companion s G.dual := by
  intro t σ c
  rw [dual_fiber, dual_toArithmeticSystem, ArithmeticSystem.wind, ArithmeticSystem.dual_tr]
  exact (h t σ c).dual

end HodgeSystem.Companion

namespace Panel.Companion

variable {X : Panel p H n} {Y : Panel p H m}

lemma pull (h : X.Companion s G) (f : Pass J H) {s' : J.Mark} (e : f.lift s' = s) :
    (X.pull f).Companion s' G := by
  subst s
  intro t σ c
  rw [pull_toRail, HodgeSystem.pull_fiber, HodgeSystem.pull_toArithmeticSystem, ArithmeticSystem.pull_wind, pull_P, pull_P]
  exact h ..

lemma tensor (h : X.Companion s G) (h' : Y.Companion s L) :
    (X.tensor Y).Companion s (G.tens L) := by
  intro t σ c
  rw [tensor_toRail, HodgeSystem.tensor_fiber, HodgeSystem.tensor_toArithmeticSystem, ArithmeticSystem.wind, ArithmeticSystem.tensor_tr,
    tensor_P, tensor_P, twist_glTens, ← map_inv, ← map_mul]
  exact (h t σ c).tens (h' t σ c)

lemma sum (h : X.Companion s G) (h' : Y.Companion s L) :
    (X.sum Y).Companion s (G.sum L) := by
  intro t σ c
  rw [sum_toRail, HodgeSystem.sum_fiber, HodgeSystem.sum_toRod, ArithmeticSystem.wind, ArithmeticSystem.sum_tr,
    sum_P, sum_P, twist_glSum, ← map_inv, ← map_mul]
  exact (h t σ c).sum (h' t σ c)

lemma dual (h : X.Companion s G) :
    X.dual.Companion s G.dual := by
  intro t σ c
  rw [dual_toRail, HodgeSystem.dual_fiber, HodgeSystem.dual_toArithmeticSystem, ArithmeticSystem.wind, ArithmeticSystem.dual_tr,
    dual_P, dual_P, twist_glDual, ← map_inv, ← map_mul]
  exact (h t σ c).dual

end Panel.Companion

namespace HodgeSystem.Companion

variable [Drift] {k : IntermediateField ℚ ℂ} [IsAlgClosed k] {D : Desk k}
  {X : HodgeSystem p D n} {Y : HodgeSystem p D m}

lemma sub (h : X.Companion D.zero G)
    (hX : ∀ z, Continuous (fun t => ((X.fiber t).action z).val))
    {S : Submodule ℂ (n → ℂ)} (hS : G.IsSub S) :
    ∃ (D' : Desk k) (e : D ≤ D'), (X.pull (Desk.arrow e)).IsSub S :=
  Drift.sub hX fun t σ c => (h t σ c).transfer_sub hS

lemma hom (h : X.Companion D.zero G) (h' : Y.Companion D.zero L)
    (hX : ∀ z, Continuous (fun t => ((X.fiber t).action z).val))
    (hY : ∀ z, Continuous (fun t => ((Y.fiber t).action z).val))
    {f : Matrix m n ℂ} (hf : G.IsHom L f) :
    ∃ (D' : Desk k) (e : D ≤ D')
      (g : (X.pull (Desk.arrow e)).Map (Y.pull (Desk.arrow e))),
      g.β.map (algebraMap ℚ ℂ) = f :=
  Drift.hom hX hY fun t σ c => (h t σ c).transfer_hom (h' t σ c) hf

end HodgeSystem.Companion

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
