module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Engine
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Rect
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Station
public import OAI.NumberTheory.Langlands.Calibration.Optimal
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Outgoing
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Fuse: a component coupling

The main output of a component pairing engine. Compare `Run`. The most
important difference is that the identification with the explicit
wire can be just a roof at this stage; we use that roof to transport
the kernel relation on every spectator wire.

`Fired` means the component engine is capable of supplying this coupling,
with desired scores on any finite family of approximately rectangular masks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Engine

open scoped Ac

variable {A : Ac.{0}} [Tensor A] [Abel A] {s : Format}

/-- Component coupling. -/
structure Fuse (e : Engine A s) (X : A) where
  p : Program X
  env : Ac.{0}
  [abel : Abel env]
  [measured : Measured env]
  loc : AF e.coeff env
  raw : AF A env
  mu : AF e.cat.ac env
  d : AT (e.box.seq loc) mu
  bridge : AI ((((tLeft p.bat).seq (tLeft X)).seq e.real).seq loc)
    ((tLeft p.wire).seq raw)

attribute [instance] Fuse.abel Fuse.measured

variable {e : Engine A s} {X : A}

def loss (e : Engine A s) (Y : e.cat) : ℝ :=
  ∑ j ∈ Finset.range (s.depth + 2),
    len e.coeff (obs e.box Y (j+1))

namespace Fuse

variable (f : Fuse e X)

def internalCut {v : A} (U : Sb (X ⊗ₒ v)) : Sb (f.raw (f.p.wire ⊗ₒ v)) :=
  (f.bridge.app v).hom.push ((e.real.seq f.loc).sub (amp f.p.bat U))

def literalCut {v : A} (U : Sb (X ⊗ₒ v)) : Sb (f.raw (f.p.wire ⊗ₒ v)) :=
  f.raw.sub (padL f.p.bat U)

def score {v : A} (U : Sb (X ⊗ₒ v)) : ℝ :=
  (len f.env).sbDist (f.internalCut U) (f.literalCut U)

def prekernel (θ : e.Theta X) (a : A) : Sb (f.loc (e.real (X ⊗ₒ a))) :=
  (f.loc.map (θ.inWire a)).push (f.loc.map (θ.inBox a) ≫ₐ f.d.app _).ker

structure Sound [Measured A] (θ : e.Theta X) (χ : e.cat → ℝ) : Prop where
  charge : IsCharge χ
  charge_bound (Y : e.cat) : |χ Y| ≤ 4 * e.price.mass Y
  battery : len A f.p.bat = 1
  loc : f.loc.Scales 1
  raw : f.raw.Scales 1
  cohom : f.mu.Cohom
  bound (Y : e.cat) : len f.env (f.mu (e.cat.pack Y)) ≤ 4 * e.price.mass Y
  value {Y} : e.price.Icc (-1/5) (1/5) Y →
    χ Y = len f.env (f.mu (e.cat.pack Y))
  defect {Y} : e.price.Icc (-1/5) (1/5) Y →
    len f.env ((f.d.app (e.cat.pack Y)).range.quot) ≤ e.loss Y
  kernel (v : A) :
    (f.bridge.app v).hom.push (f.prekernel θ (f.p.bat ⊗ₒ v)) =
      f.raw.sub ((tRight v).sub f.p.cut)
  amplify (B : A) {v : A} (U : Sb (X ⊗ₒ v)) :
    f.score (amp B U) = len A B * f.score U

end Fuse

variable [Measured A]

/-- Capable of fusing. -/
def Fired (θ : e.Theta X) (χ : e.cat → ℝ) : Prop :=
  ∀ {ι : Type} [Finite ι] {v : ι → A} {U : ∀ i, Sb (X ⊗ₒ v i)} {r : ι → ℝ},
    (∀ i, RectApprox (U i) (r i)) →
    ∀ {ε : ℝ}, 0 < ε →
    ∃ f : Fuse e X, f.Sound θ χ ∧ ∀ i, f.score (U i) ≤ 2 * r i + ε

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Engine

end

/-!
# Making the joint box reading
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Engine

open scoped Ac
open Calibration ActionA

variable {A : Ac.{0}} [Tensor A] {s : Format} {e : Engine A s}

abbrev boxMod (e : Engine A s) := e.boxData.promote

/-- Internal half of a component coupling. -/
structure Bend (e : Engine A s) where
  env : Ac.{0}
  [abel : Abel env]
  [measured : Measured env]
  action : ActionA env A
  loc : ModFun e.coeffAction action
  mu : ModFun e.action action
  d : ModTrans (e.boxMod.seq loc) mu

attribute [instance] Bend.abel Bend.measured

variable [Abel A] [Measured A]

structure Bend.Sound (b : Bend e) (χ : e.cat → ℝ) : Prop where
  coherent : b.action.Coherent
  real : b.action.IsRealizable
  loc : b.loc.toAF.Scales 1
  cohom : b.mu.toAF.Cohom
  bound (Y : e.cat) : len b.env (b.mu (e.cat.pack Y)) ≤ 4 * e.price.mass Y
  value {Y} : e.price.Icc (-1/5) (1/5) Y →
    χ Y = len b.env (b.mu (e.cat.pack Y))
  defect {Y} : e.price.Icc (-1/5) (1/5) Y →
    len b.env ((b.d.app (e.cat.pack Y)).range.quot) ≤ e.loss Y

abbrev act (e : Engine A s) (X : e.cat) (a : A) :=
  (e.action.right a).untri.obj X


namespace Good

variable (ge : e.Good) (m : e.coeffAction.IsMeasured)
include ge m

theorem box_act (X) (a) (j) :
    len e.coeff (obs e.box (e.act X a) j) = len e.coeff (obs e.box X j) * len A a := by
  unfold obs
  rw [← m.len_mul, (len e.coeff).iso
    (e.boxData.move (e.cat.pack (e.cat.shift X j)) a)]
  exact ((len e.coeff).iso (e.box.sampleIso ((ge.exact a).shift X j).some)).symm

theorem loss_act (X) (a) : e.loss (e.act X a) = e.loss X * len A a := by
  simp only [loss, ge.box_act m, Finset.sum_mul]


theorem defect {b : Bend e} (m' : b.action.IsMeasured)
    (scale : b.loc.toAF.Scales 1) (co : b.mu.toAF.Cohom)
    (optim : Optimal b.d)
    (bound : ∀ X, len b.env (b.mu (e.cat.pack X)) ≤ 4 * e.price.mass X)
    (high : ∀ X, e.price.High (3/5) X → IsZeroA (b.mu (e.cat.pack X)))
    {X} (hx : e.price.Ge (-1) X) :
    len b.env ((b.d.app (e.cat.pack X)).range.quot) ≤ e.loss X := by
  have co' : (e.boxMod.seq b.loc).toAF.Cohom :=
    fun _ _ _ _ _ t => scale.exact.map_exact (ge.projects.cohom s.box t)
  apply optim.cokernel_le m' co' co
  intro a _ U f
  change _ ≤ (len b.env).rk (b.loc.map (e.box.map f)) + _
  rw [scale.rk_eq, ← ge.loss_act m]
  apply ge.projects.rk_outgoing co bound high (A := e.act X a) f.untri
  intro j hj
  apply len_faithful e.coeff
  rw [ge.box_act m, (len e.coeff).isZero (ge.projects.tail_obs hx _ j hj), zero_mul]

end Good

theorem Good.bend [TensorMeasured A] [Law.EnvelopeAPI] (join : Law.JoinPrinciple A)
    (ge : e.Good) {χ} (spark : Spark e.action e.price χ) :
    ∃ b : e.Bend, b.Sound χ := by
  obtain ⟨w, pw, bw, sup, val⟩ := spark.probe
  obtain ⟨D, _, _, U, F, u, c, f, range⟩ := pw.model
  obtain ⟨H, _, _, V, loc, j, d, v, c', eloc, ej, opt⟩ :=
    exists_optimal join ge.real u e.boxMod F
  let b : e.Bend := ⟨H, V, loc, F.seq j, d⟩
  have co : b.mu.toAF.Cohom := fun _ _ _ _ _ t => ej.exact.map_exact (f t)
  have eq (X) : len b.env (b.mu (e.cat.pack X)) = w X := (ej.len_eq _).trans (range X)
  have bound (X) : len b.env (b.mu (e.cat.pack X)) ≤ 4 * e.price.mass X := by
    rw [eq]
    exact (le_abs_self _).trans (bw X)
  refine ⟨b, c' ge.coeffCoh (c ge.coherent), v, eloc, co, bound,
    fun {X} hx => (val X hx).trans (eq X).symm, fun {X} hx => ?_⟩
  apply ge.defect ge.real.measured v.measured eloc co opt bound
  · intro Y hy
    exact (len_faithful b.env).eq_zero.mp ((eq Y).trans (sup.high hy))
  · exact fun _ lt => hx.1 (lt.trans (by norm_num))

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Engine
