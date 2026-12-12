module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.HolomorphicMotion
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.TransportLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Transport
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ComparisonDerivative
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.TestCharts.DeRham.Taylor
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Taylor reading on the actual arc

We read formal transport as the Taylor series of transport
by marking-periods. Also a version over the whole local algebraic
base, where the coefficients are regular functions.
Proof ingredients for *Arithmetic estimates* §8 (analytic flags on arcs).

Adaptations:
* Taylor relation calculus modeled on OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Law `Tie`.
* Taylor along an étale direction: direct use of
  OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.TestCharts.DeRham.Direction; Taylor recognition like there in
  Play (`note_eq`) and Puiseux.Straight (`expansion` etc.).
* Taylor reading of the transport: compare
  Curves.Integrals.HolMat (`taylor_directHol`) for words on curves,
  OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector.Height.Transport for a blown-out
  coefficientwise jet calculation in a related setting.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Matrix PowerSeries Filter
open scoped _root_.Topology

-- guard defeq
set_option maxHeartbeats 30000

/-- Reading a power series by a germ. -/
@[expose] def HasTaylorGerm (f : ℂ → ℂ) (r : ℂ⟦X⟧) : Prop :=
  AnalyticAt ℂ f 0 ∧ taylorSeries 0 f = r

namespace HasTaylorGerm

variable {f g : ℂ → ℂ} {r s : ℂ⟦X⟧}

lemma make (h : AnalyticAt ℂ f 0) : HasTaylorGerm f (taylorSeries 0 f) := ⟨h,rfl⟩

lemma eq_iff (h : HasTaylorGerm f r) (k : HasTaylorGerm g s) : r = s ↔ f =ᶠ[𝓝 0] g := by
  rw [← h.2, ← k.2, taylorSeries_eq_iff h.1 k.1]

lemma cc (h : HasTaylorGerm f r) : constantCoeff r = f 0 := by
  rw [← h.2, constantCoeff_taylorSeries]

lemma congr (h : HasTaylorGerm f r) (e : f =ᶠ[𝓝 0] g) : HasTaylorGerm g r :=
  ⟨h.1.congr e, (taylorSeries_congr e.symm).trans h.2⟩

lemma const (a : ℂ) : HasTaylorGerm (fun _ => a) (C a) :=
  ⟨analyticAt_const, taylorSeries_const ..⟩

lemma zero : HasTaylorGerm (fun _ => 0) 0 := by simpa using const 0

lemma self : HasTaylorGerm id X :=
  ⟨analyticAt_id, by simp⟩

lemma add (h : HasTaylorGerm f r) (k : HasTaylorGerm g s) : HasTaylorGerm (fun z => f z + g z) (r + s) :=
  ⟨h.1.add k.1, by rw [taylorSeries_fun_add h.1 k.1, h.2, k.2]⟩

lemma sub (h : HasTaylorGerm f r) (k : HasTaylorGerm g s) : HasTaylorGerm (fun z => f z - g z) (r - s) :=
  ⟨h.1.sub k.1, by rw [taylorSeries_fun_sub h.1 k.1, h.2, k.2]⟩

lemma mul (h : HasTaylorGerm f r) (k : HasTaylorGerm g s) : HasTaylorGerm (fun z => f z * g z) (r * s) :=
  ⟨h.1.mul k.1, by rw [taylorSeries_fun_mul h.1 k.1, h.2, k.2]⟩

lemma deriv (h : HasTaylorGerm f r) : HasTaylorGerm (deriv f) (derivative (R := ℂ) r) :=
  ⟨h.1.deriv, by rw [taylorSeries_deriv, h.2]⟩

lemma sum {ι : Type*} [Fintype ι] {f : ι → ℂ → ℂ} {r : ι → ℂ⟦X⟧}
    (h : ∀ i, HasTaylorGerm (f i) (r i)) :
    HasTaylorGerm (fun z => ∑ i, f i z) (∑ i, r i) := by
  refine ⟨?_, ?_⟩
  · simpa [← Finset.sum_apply] using Finset.analyticAt_sum Finset.univ (fun i _ => (h i).1)
  rw [taylorSeries_fun_sum (fun i _ => (h i).1)]
  exact Finset.sum_congr rfl fun i _ => (h i).2

end HasTaylorGerm

variable {m n k : Type}

/-- Reading entrywise. -/
@[expose] def HasTaylorMatrix (f : ℂ → Matrix m n ℂ) (A : Matrix m n ℂ⟦X⟧) : Prop :=
  ∀ i j, HasTaylorGerm (fun z => f z i j) (A i j)

namespace HasTaylorMatrix

variable {f g : ℂ → Matrix m n ℂ} {A B : Matrix m n ℂ⟦X⟧}

lemma ofAnalytic (h : ∀ i j, AnalyticAt ℂ (fun z => f z i j) 0) :
    ∃ A, HasTaylorMatrix f A :=
  ⟨of fun i j => taylorSeries 0 fun z => f z i j, fun i j => .make (h i j)⟩

lemma cc (h : HasTaylorMatrix f A) : A.map constantCoeff = f 0 :=
  Matrix.ext fun i j => (h i j).cc

lemma const (V : Matrix m n ℂ) : HasTaylorMatrix (fun _ => V) (V.map C) :=
  fun i j => HasTaylorGerm.const (V i j)

lemma one [DecidableEq m] : HasTaylorMatrix (fun _ => (1 : Matrix m m ℂ)) 1 := by
  simpa using const (1 : Matrix m m ℂ)

lemma eq (h : HasTaylorMatrix f A) (k : HasTaylorMatrix g B) (e : f =ᶠ[𝓝 0] g) : A = B :=
  Matrix.ext fun i j =>
    ((h i j).eq_iff (k i j)).mpr (e.mono fun _ h => congrArg (fun a => a i j) h)

lemma sub (h : HasTaylorMatrix f A) (k : HasTaylorMatrix g B) : HasTaylorMatrix (fun z => f z - g z) (A - B) :=
  fun i j => (h i j).sub (k i j)

lemma mul [Fintype n] {g : ℂ → Matrix n k ℂ} {B : Matrix n k ℂ⟦X⟧}
    (h : HasTaylorMatrix f A) (h' : HasTaylorMatrix g B) : HasTaylorMatrix (fun z => f z * g z) (A * B) := by
  intro i j
  simp only [mul_apply]
  exact HasTaylorGerm.sum (fun l => (h i l).mul (h' l j))

end HasTaylorMatrix

variable {H : Hall} {p : ℕ} [Fact p.Prime]

namespace Glass

variable {g : ℂ → H.Mark}

/-- The arc defined by Taylor expansions. -/
def expansion (h : Glass g 0) : H.A →+* ℂ⟦X⟧ :=
  (taylorSeriesHom 0).toRingHom.comp
    ((RingHom.pi fun z => H.eval (g z)).codRestrict _ h.hol)

lemma hum (h : Glass g 0) (a : H.A) :
    HasTaylorGerm (fun z => H.eval (g z) a) (h.expansion a) :=
  .make (h.hol a)

open KaehlerDifferential

open Classical in
/-- As a germ, evaluate a form a point at a time. -/
def run (g : ℂ → H.Mark) (z : ℂ) : Tang (g z) :=
  if h : Glass g z then h.tangentAt rfl 1 else 0

lemma run_eq {z} (hz : Glass g z) : run g z = hz.tangentAt rfl 1 :=
  dite_eq_left hz

lemma hum_run (h : Glass g 0) (a : Ω[H.A⁄ℚ]) :
    HasTaylorGerm (fun z => run g z a)
      (impulse h.expansion ((derivative (R := ℂ)).restrictScalars ℚ) a) := by
  have : a ∈ Submodule.span H.A (Set.range (D ℚ H.A)) := by
    rw [span_range_derivation]
    trivial
  induction this using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨a,rfl⟩ := ha
    rw [impulse_D]
    refine (h.hum a).deriv.congr ?_
    filter_upwards [h.eventually] with z hz
    rw [run_eq hz, tangentAt_D, fderiv_apply_one_eq_deriv]
  | zero => simpa using HasTaylorGerm.zero
  | add _ _ _ _ hx hy => simpa using hx.add hy
  | smul a _ _ hx =>
    simpa only [LinearMap.map_smulₛₗ, smul_eq_mul] using (h.hum a).mul hx

end Glass

variable [DecidableEq n] [Fintype n]

namespace Panel

variable {X : Panel p H n} {g : ℂ → H.Mark}

open scoped Matrix.Norms.Operator

/-- Comparison itself. -/
lemma Roll.hasTaylorMatrix_P {T : Matrix n n ℂ⟦X⟧} (hX : X.Sound) (h : Glass g 0)
    (ht : X.Roll h.expansion T) :
    HasTaylorMatrix (fun z => (X.P (g z)).val) ((X.P (g 0)).val.map C * T) := by
  let M z := (X.P (g z)).val
  let B z := X.conn.map (Glass.run g z)
  have hb : HasTaylorMatrix B (X.matrix h.expansion ((derivative (R := ℂ)).restrictScalars ℚ)) :=
    fun i j => h.hum_run (X.conn i j)
  obtain ⟨A,ha⟩ := HasTaylorMatrix.ofAnalytic (f := M) (hX.analyticAt h).op_apply
  convert ha using 1
  refine IVP.unique (ht.pre _) ?_ ?_
  · ext i j : 1
    refine ((ha i j).deriv.eq_iff (ha.mul hb i j)).mpr ?_
    filter_upwards [h.eventually] with z hz
    have : HasDerivAt M (M z * B z) z := by
      dsimp only [M,B]
      rw [Glass.run_eq hz, ← hX.conn.fderiv]
      exact (hX.analyticAt hz).differentiableAt.hasFDerivAt.hasDerivAt
    exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp this i) j).deriv
  · rw [ha.cc, Matrix.map_mul, ht.init, Matrix.mul_one]
    exact Matrix.ext fun i j => constantCoeff_C _

lemma Roll.hasTaylorMatrix {T : Matrix n n ℂ⟦X⟧} (hX : X.Sound) (h : Glass g 0)
    (ht : X.Roll h.expansion T) :
    HasTaylorMatrix (fun z => ((X.P (g 0))⁻¹ * X.P (g z)).val) T := by
  have e := (HasTaylorMatrix.const ((X.P (g 0))⁻¹).val).mul (ht.hasTaylorMatrix_P hX h)
  rw [← Matrix.mul_assoc, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one, Matrix.one_mul] at e
  · exact e
  all_goals simp

end Panel

namespace PointedArc

/-! Series on the sprig. -/

open OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.TestCharts.DeRham

private def dir (S : PointedArc H) : Direction H.A S.J.A :=
  ⟨S.base.ψ, S.tip, S.et.formallyEtale⟩

/-- The arc over the algebraic base. -/
def stem (S : PointedArc H) : S.J.A →+* H.A⟦X⟧ :=
  (PowerSeries.map S.sect.ψ).comp S.dir.series

section

variable (S : PointedArc H)

lemma stem_cc (a) : constantCoeff (S.stem a) = S.sect.ψ a :=
  congrArg S.sect.ψ (S.dir.constantCoeff_series a)

lemma stem_base (a) : S.stem (S.base.ψ a) = C a := by
  have : S.sect.ψ (S.base.ψ a) = a := congrArg (fun f => f.ψ a) S.comp
  rw [stem, RingHom.comp_apply,
    show S.dir.series (S.base.ψ a) = C (S.base.ψ a) from S.dir.series_base a,
    PowerSeries.map_C, this]

lemma stem_tip : S.stem S.tip = X := by
  have : S.dir.series S.tip = C S.tip + X := S.dir.series_t
  rw [stem, RingHom.comp_apply, this, _root_.map_add, PowerSeries.map_C, PowerSeries.map_X,
    S.cut, map_zero, zero_add]

/-- Uniform reading along the sprig. -/
lemma expansion_walk [Wake] [Ripple] :
    ∀ᶠ x in 𝓝 H.zero, ∃ h : Glass (S.walk x) 0,
      h.expansion = (PowerSeries.map (H.eval x)).comp S.stem := by
  have near := (eventually_eventually_nhds.mpr S.eventually_walk_eval).and (Ripple.glass_walk S)
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually near] with x hx
  let h : Glass (S.walk x) 0 := hx.2 ℂ 0 (fun _ => x) id rfl
    ⟨continuousAt_const, fun _ => analyticAt_const⟩ analyticAt_id
  have t := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hx.1
  refine ⟨h, S.dir.ext_series ?_ ?_ ?_⟩
  · intro r
    rw [RingHom.comp_apply, show S.dir.base = S.base.ψ from rfl,
      S.stem_base, PowerSeries.map_C]
    exact ((h.hum _).eq_iff (.const _)).mpr (t.mono fun _ h => DFunLike.congr_fun h.1 r)
  · rw [RingHom.comp_apply, show S.dir.t = S.tip from rfl, S.stem_tip, PowerSeries.map_X]
    exact ((h.hum _).eq_iff .self).mpr (t.mono fun _ h => h.2)
  · intro a
    calc
      _ = _ := (h.hum a).cc
      _ = H.eval x (S.sect.ψ a) := by rw [S.walk_zero, Pass.eval_lift]; rfl
      _ = _ := congrArg (H.eval x) (S.stem_cc a).symm

end

variable {K : IntermediateField ℚ ℂ} {D : Desk K} (S : PointedArc D)

lemma formal_stem : S.Formal ((PowerSeries.map D.val).comp S.stem) where
  init := RingHom.ext fun a => congrArg D.val (S.stem_cc a)
  base := RingHom.ext fun a => by
    simp only [RingHom.comp_apply, stem_base, PowerSeries.map_C]
  tip := by rw [RingHom.comp_apply, stem_tip, PowerSeries.map_X]

lemma Formal.unique {S : PointedArc D} {r s} (hr : S.Formal r) (hs : S.Formal s) : r = s :=
  S.dir.ext_series
    (DFunLike.congr_fun (hr.base.trans hs.base.symm)) (hr.tip.trans hs.tip.symm)
    (DFunLike.congr_fun (hr.init.trans hs.init.symm))

lemma formal : ∃! r, S.Formal r :=
  ⟨_, S.formal_stem, fun _ h => h.unique S.formal_stem⟩

variable {S : PointedArc D} [Wake] [Ripple]

lemma Formal.expansion {r} (hr : S.Formal r) :
    S.glass_walk_zero.expansion = (PowerSeries.map (algebraMap K ℂ)).comp r := by
  obtain ⟨_,eq⟩ := S.expansion_walk.self_of_nhds
  have anchor : (algebraMap K ℂ).comp D.val = D.eval D.zero := by
    -- Desk.embed_comp; repeated to keep imports smaller here.
    rw [Hall.eval, D.loc_zero]
    exact RingHom.ext (fun _ => D.eq _)
  rw [eq, hr.unique S.formal_stem, ← RingHom.comp_assoc, ← PowerSeries.map_comp, anchor]

lemma Formal.reads {r} (hr : S.Formal r) (a) :
    Reads (fun z => S.J.eval (S.walk D.zero z) a) (r a) := by
  have h := S.glass_walk_zero.hum a
  rw [hr.expansion] at h
  exact h

lemma Formal.reads_roll {X : Panel p S.J n} (hX : X.Sound) {r T}
    (hr : S.Formal r) (ht : X.Roll r T) (i j) :
    Reads (fun z => ((X.P S.J.zero)⁻¹ * X.P (S.walk D.zero z)).val i j) (T i j) := by
  have h := ht.push (algebraMap K ℂ)
  rw [← hr.expansion] at h
  have e := h.hasTaylorMatrix hX S.glass_walk_zero i j
  rw [S.walk_anchor] at e
  exact e

end PointedArc
end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
