module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iceland.Blizzard
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Beacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Accel.Adaptor
import OAI.NumberTheory.Langlands.FunctorStrict

/-! # Earned comparison at this grid -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Throttle

open Calibration DG _root_.CategoryTheory _root_.Filter
open scoped Topology

set_option autoImplicit false
variable {H : Ac.{0}} [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
  {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {C : I → DGCat.{0}} [∀ i, Stable (C i)] {s : Format}
  {b : Base (U.ranked (fun _ => H)).cat} {x : Station b s}
  {K : BUP U C} {d : ∀ i, Device H s (C i).triCat}

/-- A cost presentation at specified faster charges h. -/
structure Presents (a : Throttle x K d) (V : ∀ i, Submodule ℝ ((C i).triCat → ℝ))
    (χ : b.cat → ℂ) (h : ∀ i, (C i).triCat → ℂ) (B : ℝ) : Prop where
  dir (i) : cr (h i) ∈ V i ∧ ci (h i) ∈ V i
  budget (i X) : ‖h i X‖ ≤ B * (d i).price.mass X
  tracks (Y) (X : K.pre.Obj) (e : Nonempty (a.acc.untri.obj Y ≅ K.ob X)) :
    Tendsto (fun i => h i (X.val i)) U.f (𝓝 (χ Y))

lemma Presents.gets {a : Throttle x K d} {V χ h B}
    (p : a.Presents V χ h B) :
    a.Gets V (cr χ) B ∧ a.Gets V (ci χ) B := by
  constructor
  · exact ⟨fun i ↦ cr (h i), fun i ↦
      ⟨(p.dir i).1, fun X ↦ (Complex.abs_re_le_norm _).trans (p.budget i X)⟩,
      fun Y X e ↦ (Complex.continuous_re.tendsto _).comp (p.tracks Y X e)⟩
  · exact ⟨fun i ↦ ci (h i), fun i ↦
      ⟨(p.dir i).2, fun X ↦ (Complex.abs_im_le_norm _).trans (p.budget i X)⟩,
      fun Y X e ↦ (Complex.continuous_im.tendsto _).comp (p.tracks Y X e)⟩

/-- Ready for billing real and imaginary parts. -/
lemma Presents.pledges {a : Throttle x K d} {V χ h B}
    (p : a.Presents V χ h B) (ha : a.Good) (w : ∀ i, Wick (d i) (V i)) :
    Pledge x (cr χ) B ∧ Pledge x (ci χ) B :=
  ⟨⟨_, _, _, _, _, a, w, ha, p.gets.1⟩,
    ⟨_, _, _, _, _, a, w, ha, p.gets.2⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Throttle

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iceland

open Emission Supply Pair Illum DG Cryos Lab

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] [Db.Law]
variable {I : Type} {U : UFrame I} {f : Starlight} {F : Face}

section
variable {m : f.records I} {O : Objective (f.years I) U F m} {g : Focus O}
    {e : Spool f U} (k : Mount e g) (r : Illum.Lens g) {a : O.Scope} (u : a.Open)
    {ι : Type} [Finite ι] {dims : ι → ℕ} {p : Panel dims}
    (band : (r.album a).Band p) (b : Budget) (P : Price O.C)

lemma motor_nozzle :
    (k.setup r u).motor band b P = nozzle k r u band b P (.id _) := by
  unfold nozzle Camera.invite
  rw [TFun.id_seq]
  rfl

end

/-- The direction-presentation input for the pairing reader,
earned at the given box comparison. -/
theorem earn [VaporAPI f.H U]
    {c : Seal.Mode} {A : f.S.Request} {G : Face} {i : (f.S.theme I).Pad U}
    (x : StarFinder f U F i.data c)
    {e : Spool f U} {k : Mount e x.focus} {r : Illum.Lens x.focus}
    {a : (f.bare U F i.data c).Scope} {u : a.Open}
    {ι : Type} [Finite ι] {dims : ι → ℕ} {p : Panel dims}
    {band : (r.album a).Band p} {b : Budget}
    {z} (hz : z ∈ F.cone.tube)
    (fits : band.Fits b ((f.bare U F i.data c).venue.P.price z))
    (rld : Reload (f.accel c A F G i) k r u)
    {t : Pair.Flash rld.reel e.cast ((k.setup r u).box band b)} (ht : t.Upright)
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] {j : TFun N f.H}
    {χ h} (bora : Bora f c A F G i j χ h)
    {L} (cost : Budgeted (f.bare U F i.data c).venue.P χ h z L) :
    let v := (rld.wired ht hz fits).throttle
    let P := (f.bare U F i.data c).venue.P.price z
    let V := Calibration.dir (k.invite (j.seq (.id _))) P
    v.Presents (fun _ ↦ V) χ h L := by
  rw [TFun.seq_id]
  refine ⟨bora.admits x k hz, cost.hi, fun Y X e ↦ bora.beckons Y X ?_⟩
  exact ⟨(rld.same.some.symm.app Y).trans e.some⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Iceland
