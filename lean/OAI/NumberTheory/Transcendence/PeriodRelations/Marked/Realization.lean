module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Template
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Restriction

/-!
# Realization guarantees for marked families

`Marked.Core` node. Thus in downstream uses with instance `[Core]`:

* `(Core.frame r).period_cell`, etc., allowing one to use any model of the fiber.
* `(Core.sound T).geometric`, `.stable`, `.reads`, etc.,
  giving the realization guarantees for any Template.
* Restriction (pullback of markings in families): `Core.frame_restrict`,
  `Core.restrict`.

This includes compatibility with complex-fiber period evaluation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked
open AlgebraicGeometry Groups Matrix MumfordTate

variable {A B : Type} [CommRing A] [CommRing B]
variable {n : Type}
variable {X : Cell (SchFT A)} {i : ℤ}

def Frame.Restricts (r : Frame X i n) {u : A →+* B} (x : Fiber X u)
    (r' : Frame x.cell i n) : Prop :=
  ∀ {k : Type} [Field k] (s : k →+* ℂ) {t : B →+* k} (y : Fiber x.cell t),
    r'.frames s y = r.frames s (x.comp y)

variable [DecidableEq n] [Fintype n]

def LatticeStable {K : IntermediateField ℚ ℂ} (Y : MumfordTate.Sys K n) : Prop :=
  ∀ (p : Nat.Primes) (σ : GK K), Y.rhoAdic p σ ∈
    Set.range (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]))

structure Template.Restricts (T : Template A n) (u : A →+* B) (T' : Template B n) : Prop where
  eval {K : IntermediateField ℚ ℂ} [NumberField K] (t : B →+* K) :
    T'.eval t = T.eval (t.comp u)
  period (s : B →+* ℂ) :
    T'.period s = T.period (s.comp u)
  gsys {k : Type} [Field k] (s : k →+* ℂ) (t : B →+* k) :
    T'.gsys s t = T.gsys s (t.comp u)

structure Frame.Sound (r : Frame X i n) : Prop where
  integral {k : Type} [Field k] (s : k →+* ℂ) {t : A →+* k} (x : Fiber X t) :
    x.cell.IntegralBasis (Sp.pt s) i (r.frames s x).b
  arch {k l : Type} [Field k] [Field l] (s : k →+* ℂ) (s' : l →+* ℂ)
    {t : A →+* k} {t' : A →+* l} (h : s.comp t = s'.comp t') (x : Fiber X t) (x' : Fiber X t')
    (K : IntermediateField ℚ ℂ) :
    (r.frames s x).arch K = (r.frames s' x').arch K
  period_cell {k : Type} [Field k] (s : k →+* ℂ) {t : A →+* k} (x : Fiber X t) :
    (Template.cell r).period (s.comp t) = (r.frames s x).period
  gsys_cell {k : Type} [Field k] (s : k →+* ℂ) {t : A →+* k} (x : Fiber X t) :
    (Template.cell r).gsys s t = r.gsys s x
  eval_cell {K : IntermediateField ℚ ℂ} [NumberField K] {t : A →+* K} (x : Fiber X t) :
    (Template.cell r).eval t = r.sys x

structure Template.Sound (T : Template A n) : Prop where
  geometric {K : IntermediateField ℚ ℂ} [NumberField K] (t : A →+* K) :
    MumfordTate.Geometric Deep.comparisonPP K (T.eval t)
  stable {K : IntermediateField ℚ ℂ} [NumberField K] (t : A →+* K) :
    LatticeStable (T.eval t)
  reads {K : IntermediateField ℚ ℂ} [NumberField K] (t : A →+* K) :
    RSys.Reads ((MumfordTate.sysRule Deep.comparisonPP K).reader (algebraMap K ℂ))
      (T.gsys (algebraMap K ℂ) t) (T.eval t)
  eval_base {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (t : A →+* K) (h : K ≤ L) :
    T.eval ((IntermediateField.inclusion h).toRingHom.comp t) = (T.eval t).base h
  eval_P {K : IntermediateField ℚ ℂ} (t : A →+* K) :
    (T.eval t).P = T.period ((algebraMap K ℂ).comp t)
  nori {k : Type} [Field k] (s : k →+* ℂ) (t : A →+* k) :
    IsNori s (T.gsys s t)
  res {k l : Type} [Field k] [Field l] (s : k →+* ℂ) (t : A →+* k)
    (u : k →+* l) (s' : l →+* ℂ) (h : s'.comp u = s) (g : Gauge s') :
    (T.gsys s t).T (Gauge.res u h g) = (T.gsys s' (u.comp t)).T g
  jump {k : Type} [Field k] (s : k →+* ℂ) (t : A →+* k)
    (σ : GalC) (h : ∀ x : k, σ (s x) = s x) :
    (T.gsys s t).T (MumfordTate.jumpGauge s σ)
      = (T.period (s.comp t))⁻¹ * twist σ (T.period (s.comp t))

class Core : Prop where
  frame {A : Type} [CommRing A] {X : Cell (SchFT A)} {i : ℤ}
    {n : Type} [DecidableEq n] [Fintype n] (r : Frame X i n) :
    r.Sound
  sound {A : Type} [CommRing A]
    {n : Type} [DecidableEq n] [Fintype n] (T : Template A n) :
    T.Sound
  frame_restrict {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℚ B] [Algebra.FiniteType ℚ B]
    {X : Cell (SchFT A)} {i : ℤ} {n : Type}
    (r : Frame X i n) {u : A →+* B} (x : Fiber X u) :
    ∃ r', r.Restricts x r'
  restrict {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℚ B] [Algebra.FiniteType ℚ B]
    {n : Type} [DecidableEq n] [Fintype n]
    (T : Template A n) (u : A →+* B) :
    ∃ T', T.Restricts u T'

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
