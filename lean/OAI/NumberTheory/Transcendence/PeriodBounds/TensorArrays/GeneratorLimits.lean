module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Geometry
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeLaws
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ThermalVolumes
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Radius
import OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.GaussianWidth

/-!
# Generator hub limits and geometry

Adapted from Schanuel.Presentation (esp. Borne, Hub, Sector and TensorBound),
PadicSchanuel.Lattices and Schanuel.Shear.Sample.
Also including minor adaptation of Tensor.Tropical.Object.
-/

noncomputable section
public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.Schanuel.Spectrum TensorArrays
open Tensor Tensor.Flat Filter Topology
open scoped Classical

namespace Wheel

variable (o : Wheel) {X Y : Type}

lemma face_pos [Finite X] [Nonempty X] (g : Gen X) (h : ℝ) : 0 < o.face g h := by
  induction o using Wheel.split
  · exact g.face_pos ..
  · exact g.face_posₚ ..

variable [Fintype X] [Fintype Y]

lemma fee_anti (g : Gen X) : Antitone (o.fee g) := by
  induction o using Wheel.split
  · exact g.fee_anti _
  · exact g.fee_antiₚ _

lemma tends_fee (g : Gen X) :
    Tendsto (o.fee g) atTop (𝓝 (o.vol g)) := by
  induction o using Wheel.split
  · exact Gen.tends_fee g _
  · exact Gen.tends_feeₚ g _

lemma tends_displaced [Nonempty X] (g : Gen X) (y : ℝ) :
    Tendsto (fun h =>
      Real.log (o.cost (g.portLayout.scene (loc (o.side.sign * h) y) X) (vec g.mat)) -
        o.offset h * Real.log (Fintype.card X))
      atTop (𝓝 (o.vol g)) := by
  induction o using Wheel.split
  · exact Gen.tends_offset g _ y
  · exact Gen.tends_offsetₚ g _ y

lemma vol_empty [IsEmpty X] (g : Gen X) :
    o.vol g = 0 := by
  induction o using Wheel.split
  · exact Gen.vol_empty g _
  · exact Gen.vol_emptyₚ g _

lemma vol_eq (g : Gen X) :
    o.vol g = o.total g / Fintype.card X := by
  induction o using Wheel.split
  · exact Gen.vol_eq g _
  · exact Gen.vol_eqₚ g _

lemma vol_prod [Nonempty X] [Nonempty Y] (g : Gen X) (g' : Gen Y) :
    o.vol (g.prod g') = o.vol g + o.vol g' := by
  induction o using Wheel.split
  · exact Gen.vol_prod g g' _
  · exact Gen.vol_prodₚ g g' _

lemma vol_wire [Nonempty X] (y : ℝ) :
    o.vol (Gen.wire y X) = 0 := by
  induction o using Wheel.split
  · exact Gen.vol_wire _ y
  · exact Gen.vol_wireₚ _ y

lemma vol_reindex (g : Gen X) (e : Y ≃ X) :
    o.vol (g.rows e e.injective) = o.vol g := by
  induction o using Wheel.split
  · exact Gen.vol_reindex g _ e
  · exact Gen.vol_reindexₚ g _ e

lemma total_reindex (g : Gen X) (e : Y ≃ X) :
    o.total (g.rows e e.injective) = o.total g := by
  induction o using Wheel.split
  · exact Gen.total_reindex g _ e
  · exact Gen.total_reindexₚ g _ e

lemma total_push [DecidableEq X] (g : Gen X) (M : Matrix X X ℂ) (h : Surj M) :
    o.total (g.push M h) = o.total g + o.t * Real.log (o.v M.det) := by
  induction o using Wheel.split
  · exact Gen.total_push g M h _
  · exact Gen.total_pushₚ g M h _

lemma vol_push [DecidableEq X] (g : Gen X) (M : Matrix X X ℂ) (h : Surj M) :
    o.vol (g.push M h) = o.vol g + o.t / Fintype.card X * Real.log (o.v M.det) := by
  rw [vol_eq, vol_eq, total_push]; ring

lemma collapse_bound (g : Gen X) :
    ∃ C, ∀ h, |Real.log (o.face g h) - Real.log (o.face (collapse g) h)| ≤ C := by
  refine ⟨g.portLayout.foldCost, fun h => ?_⟩
  suffices |o.fee g h - o.fee (collapse g) h| ≤ g.portLayout.foldCost by
    simpa [fee] using this
  induction o using Wheel.split
  · exact g.fee_folded ..
  · exact g.fee_foldedₚ ..

lemma singular_volume (b : VolumeData) [DecidableEq X] (g : Gen X) (s : LogSVD g.mat) :
    (Wheel.arch b).vol (collapse g) = b.t / Fintype.card X * ∑ i, s.pitch i := by
  rw [Wheel.vol_arch, Gen.vol_eq, Gen.total_atom _ _ 0 (PortLayout.atom_bank ..),
    show depth (collapse g).mat = _ from s.depth_eq]
  ring

lemma singular_price (b : VolumeData) [DecidableEq X] [Nonempty X]
    (g : Gen X) (s : LogSVD g.mat) (h : ℝ) (hh : 0 ≤ h) :
    Real.log ((Wheel.arch b).face (collapse g) h) =
      (h + b.t / 2) * Real.log (∑ i, Real.exp (b.t * s.pitch i / (h + b.t / 2))) := by
  have ed : dist (b.hub h) (wall 0) = h := by
    rw [VolumeData.hub, Side.dist_hub_wall, zero_pow (by decide), add_zero, Real.sqrt_sq hh]
  have ht := b.tpos
  have hw : 0 < h + b.t / 2 := by positivity
  have eq := (collapse g).mass_atom b h s 0 (PortLayout.atom_bank ..)
  rw [ed, Gen.fee_mass _ _ _ hw] at eq
  rw [← eq, Real.log_rpow ((collapse g).face_pos b h), ← mul_assoc, mul_inv_cancel₀ hw.ne',
    one_mul]
  rfl

lemma wire_price (b : VolumeData) [Nonempty X] (h : ℝ) (hh : 0 ≤ h) :
    Real.log ((Wheel.arch b).face (Gen.wire 0 X) h) =
      (h + b.t / 2) * Real.log (Fintype.card X) := by
  have hm : (Gen.wire 0 X).mat * ((Gen.wire 0 X).mat).conjTranspose = (1 : Matrix X X ℂ) := by
    rw [Gen.wire_mat]; simp
  simpa [LogSVD.iso] using! singular_price b _ (.iso _ hm) h hh

end Wheel

namespace TensorArrays

lemma excess (y h : ℝ) (hh : 0 < h) :
    |Real.sqrt (h ^ 2 + y ^ 2) - h| ≤ y ^ 2 / h := by
  have e : y ^ 2 / (Real.sqrt (h ^ 2 + y ^ 2) + h) = Real.sqrt (h ^ 2 + y ^ 2) - h := by
    rw [div_eq_iff (by positivity), mul_comm, ← sq_sub_sq, Real.sq_sqrt (by positivity)]
    ring
  rw [← e, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left (sq_nonneg y) hh (le_add_of_nonneg_left (Real.sqrt_nonneg _))

lemma width_one (d : Side) {w : Finset ℝ} (hw : w.Nonempty) :
    Tendsto (fun h => width (insert (d.hub h) (w.image wall)) - h) atTop (𝓝 (breadth hw)) := by
  rw [breadth, ← width_wall hw]
  exact d.tends_hub_width hw

open Tensor.Flat.Cap MeasureTheory in
private lemma width_insert_two {s : Finset Plane} (hs : s.Nonempty) (a b : Plane) :
    width (insert a (insert b s)) + width s ≤ width (insert a s) + width (insert b s) := by
  simp only [width_eq, ← mul_add, ← integral_add (integrable _) (integrable _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply integral_mono ((integrable _).add (integrable _)) ((integrable _).add (integrable _))
  intro g
  simp only [Pi.add_apply, ins (Finset.insert_nonempty _ _), ins hs]
  grind

lemma width_two (d : Side) {w : Finset ℝ} (hw : w.Nonempty) :
    Tendsto (fun h =>
        width (insert (d.hub h) (insert (d.flip.hub h) (w.image wall))) - 2 * h)
      atTop (𝓝 0) := by
  have upper := ((d.tends_hub_width hw).add (d.flip.tends_hub_width hw)).sub_const
    (width (w.image wall))
  rw [add_halves, sub_self] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with h hh
    have e : width {d.hub h, d.flip.hub h} = 2 * h := by
      rw [Tensor.Flat.Cap.width_pair, d.flip_hub, d.dist_hub, sub_neg_eq_add,
        abs_of_nonneg (add_nonneg hh hh), two_mul]
    exact sub_nonneg.mpr (e.ge.trans (OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.width_mono (by simp)
      (by simp)))
  · filter_upwards with h
    linarith [width_insert_two (hw.image wall) (d.hub h) (d.flip.hub h)]

end TensorArrays

namespace Wheel

variable (o : Wheel) {X Y : Type} [Fintype X] [Fintype Y]

lemma total_pad {g g' : Gen X} (e : g.portLayout.port → g'.portLayout.port)
    (loc : g.portLayout.net.Local g'.portLayout.net e) (inj : Function.Injective e)
    (eq : ∀ x p, g'.mat x (e p) = g.mat x p)
    (zero : ∀ x, ∀ p ∉ Set.range e, g'.mat x p = 0) : o.total g' = o.total g := by
  let i : Gen.Injection g g' := ⟨e, loc, inj, eq, zero⟩
  induction o using Wheel.split
  · exact i.total _
  · exact i.totalₚ _

lemma pulse_transport [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (L : Layout ℝ X) (M : Layout ℝ Y) (e : X ≃ Y) (loc : L.Local M e) :
    o.vol (Gen.pulse L) = o.vol (Gen.pulse M) := by
  symm
  rw [← o.vol_reindex (Gen.pulse M) e, o.vol_eq, o.vol_eq]
  congr 1
  apply o.total_pad e loc e.injective
  · intro x p
    change (1 : Matrix Y Y ℂ) (e x) (e p) = (1 : Matrix X X ℂ) x p
    change X at p
    simp only [Matrix.one_apply, e.apply_eq_iff_eq]
  · intro _ p hp
    exact (hp (e.surjective p)).elim

private lemma pulse_pi {I : Type} [Fintype I] [DecidableEq I] (V : I → Type)
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [∀ i, DecidableEq (V i)] (f : I → ℝ) :
    o.vol (Gen.pulse (Layout.pi fun i => Layout.atom (f i) (V i))) = 0 := by
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rcases isEmpty_or_nonempty I with he | ⟨⟨i⟩⟩
    · rw [o.pulse_transport _ (Layout.atom 0 _) (Equiv.refl _)
        (fun _ _ _ _ _ => Subsingleton.elim ..), ← Gen.wire_pulse, vol_wire]
    · let J := {j // j ≠ i}
      let M := Layout.pi fun j : J => Layout.atom (f j) (V j)
      have h : o.vol (Gen.pulse M) = 0 :=
        ih _ (hn ▸ Fintype.card_subtype_lt (p := (· ≠ i)) (x := i) (not_not.mpr rfl))
          (fun j : J => V j) (fun j => f j) rfl
      rw [o.pulse_transport (Layout.pi fun j => Layout.atom (f j) (V j))
        ((Layout.atom (f i) (V i)).prod M) (Equiv.piSplitAt i V)
        (fun _ _ _ h => ⟨h i, fun _ => h _⟩),
        ← Gen.pulse_prod, vol_prod, ← Gen.wire_pulse, vol_wire, h, add_zero]

lemma vol_pulse [DecidableEq X] [Nonempty X] (L : Layout ℝ X) : o.vol (Gen.pulse L) = 0 := by
  let := L.finite_supp.fintype
  let ft (s) := Fintype.ofFinite (L.Leg s)
  rw [o.pulse_transport _ _ _ (L.local_legEquivOn L.supp le_rfl), pulse_pi]

variable {I : Type} [Fintype I] {V : I → Type} [∀ i, Fintype (V i)]

lemma total_stack (g : ∀ i, Gen (V i)) (s : Stamp (fun i => (g i).portLayout))
    {w : Finset ℝ} (hs : s.AllAt w) :
    o.total (s.stack g) = ∑ i, o.total (g i) +
      width (w.image wall) / 2 * SumAsymptotics.income (fun i => Fintype.card (V i)) := by
  have tag : (s.stack g).Tagged w (fun x => ((Equiv.refl _).symm x).1) := by
    refine ⟨hs.nonempty, hs.supp, ?_⟩
    rintro y hy ⟨i, x⟩ ⟨j, z⟩ p q rel hx hz
    obtain ⟨p, rfl⟩ : p ∈ Set.range (s.ink i) := by
      by_contra h
      exact hx (s.stack_zero _ i x h)
    obtain ⟨q, rfl⟩ : q ∈ Set.range (s.ink j) := by
      by_contra h
      exact hz (s.stack_zero _ j z h)
    exact hs.sep y hy rel
  have e (i) : o.total ((s.stack g).slice (Equiv.refl _) i) = o.total (g i) :=
    o.total_pad _ (s.loc i) (s.injective i) (s.stack_ink g i)
      (fun x _ h => s.stack_zero g i x h)
  simp_rw [← e]
  induction o using Wheel.split
  · exact tag.total _
  · exact tag.totalₚ _

private lemma income_div (d : I → ℝ) (D : ℝ) (eq : ∑ i, d i = D) :
    SumAsymptotics.income d / D = -∑ i, (d i / D) * Real.log (d i / D) := by
  rw [SumAsymptotics.income, eq, show D * Real.log D = ∑ i, d i * Real.log D by
    rw [← Finset.sum_mul, eq]]
  rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : D = 0
  · simp [h]
  by_cases p : d i = 0
  · simp [p]
  rw [Real.log_div p h]
  ring

lemma vol_stack (g : ∀ i, Gen (V i)) (s : Stamp (fun i => (g i).portLayout))
    {w : Finset ℝ} (hs : s.AllAt w) :
    let p := fun i => (Fintype.card (V i) : ℝ) / Fintype.card (Sigma V)
    o.vol (s.stack g) = ∑ i, p i * o.vol (g i) +
      breadth hs.nonempty * (-∑ i, p i * Real.log (p i)) := by
  dsimp
  rw [vol_eq, total_stack _ _ _ hs, add_div, mul_div_assoc,
    income_div _ _ (by simp), width_wall hs.nonempty, breadth, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [total]
  ring
end Wheel

theorem TensorArrays.generatorGeometry : GeneratorGeometry where
  face_pos := Wheel.face_pos
  fee_anti := Wheel.fee_anti
  collapse_bound := Wheel.collapse_bound
  hub_limit := Wheel.tends_fee
  displaced := Wheel.tends_displaced
  excess := TensorArrays.excess
  stave g := ⟨LogSVD.choose _ g.surj⟩
  singular_price b _ _ _ _ g := Wheel.singular_price b g
  singular_volume b _ _ _ g := Wheel.singular_volume b g
  wire_price b _ := Wheel.wire_price b
  vol_empty := Wheel.vol_empty
  vol_reindex := Wheel.vol_reindex
  vol_push := Wheel.vol_push
  vol_stack := Wheel.vol_stack
  vol_prod := Wheel.vol_prod
  vol_wire o _ := o.vol_wire
  vol_pulse o _ _ _ _ L := o.vol_pulse L
  width_one := TensorArrays.width_one
  width_two := TensorArrays.width_two

end OAI.NumberTheory.Transcendence.PeriodBounds
