module

import OAI.NumberTheory.Langlands.ScoreCAT
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Raw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Panel.PanelBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Marking
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Sound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadClear
public import OAI.NumberTheory.Langlands.EN.Physical
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Flag
import OAI.NumberTheory.Langlands.EN.Solar
import OAI.ArithmeticGeometry.Langlands.Marker.Tag.AmpBasic
import OAI.ArithmeticGeometry.Langlands.Marker.Basic

/-!
# Thermal panels from Gaussian lifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

open ArithmeticGeometry.Langlands


open ArithmeticIntersections EN ProbabilityTheory

/-! Thermal markers specialize, and have zero height. -/

section
variable {V : Type} {G H : Geo finiteKit} (r : Solar G H)
  (W : World finiteKit V) [WorldLaw W]

private theorem heat {I : Type} [Fintype I] {A : Lab finiteKit}
    {B : I → Lab finiteKit} (p : Lab.Parts A B) (t : I → ℝ) :
    W.height (tensPi p fun i => anchor W.gen _ (t i)) = 0 := by
  classical
  refine tensPi_induct p (fun _ _ g => W.height (g W.gen (fun i => anchor W.gen _ (t i))) = 0)
    (WorldLaw.height_zero _) ?_ ?_
  · simp [anchor,WorldLaw.height_tens,WorldLaw.height_warm,WorldLaw.height_zero]
  · simp [WorldLaw.height_push]

private theorem sunshine {I : Type} [Fintype I] {A : Lab finiteKit}
    {B : I → Lab finiteKit} (p : Lab.Parts A B) (t : I → ℝ) :
    r (tensPi p fun i => anchor G _ (t i)) = tensPi p fun i => anchor H _ (t i) := by
  classical
  refine tensPi_induct p
    (fun _ _ g => r (g G (fun i => anchor G _ (t i))) = g H (fun i => anchor H _ (t i)))
    (r.map_zero _) ?_ ?_
  · intro _ _ _ _ _ ih; dsimp only; rw [r.map_tens, ih, r.map_anchor]
  · intro _ _ _ ih; dsimp only; rw [r.map_push, ih]


variable {A : Type} [AddCommGroup A] [Finite A] (S T : AddSubgroup A) {t : ℝ}

theorem height_thermo (ht : 0 ≤ t) : W.height (thermo W.gen S T t) = 0 := by
  obtain ⟨p,hS,hT⟩ := CosetPlate.exists_two S T
  rw [p.thermo_eq _ hS hT ht]
  exact heat ..

theorem solar_thermo (ht : 0 ≤ t) : r (thermo G S T t) = thermo H S T t := by
  obtain ⟨p,hS,hT⟩ := CosetPlate.exists_two S T
  rw [p.thermo_eq _ hS hT ht, p.thermo_eq _ hS hT ht]
  exact sunshine ..

open Marker

variable {ι : Type} [Finite ι] (u : Tag ι A) (M : ℕ)

theorem height_amp (ht : 0 ≤ t) : W.height (u.amp W.gen M t) = 0 :=
  height_thermo _ _ _ (div_nonneg ht (Tag.denominator_nonneg ..))

theorem solar_amp (ht : 0 ≤ t) : r (u.amp G M t) = u.amp H M t := by
  rw [Tag.amp, Tag.amp, solar_thermo _ _ _ (div_nonneg ht (Tag.denominator_nonneg ..))]
  simp only [Tag.denominator, r.rate_target]

end


variable {R : Arith} [R.Coherent] [Arith.HaveSys]

theorem unitClear {K : LabelKit} {N : Sky K R} (G : GLift N) [G.Sound]
    {A : Lab K} (t) {x : State N.gen A} (h : N.height x = 0) :
    (G.row t A).bdl.ClearRay (G.flag t x) := by
  by_cases he : x = 0
  · rw [he,G.flag_zero]
    exact (G.neutral ..).clearRay_const 0
  intro s
  have := G.level t x he s
  simpa [h,Arith.Bundle.Clear] using this


variable {N : Sky finiteKit R} (G : GLift N)
variable {ι A : Type} [Fintype ι] [AddCommGroup A] [Finite A]

abbrev tagRow (ι A : Type) [Finite ι] [AddCommGroup A] [Finite A] (M : ℕ) :=
  G.row 1 (Lab.ofFinite (Fin M → ι → A))

def tagScore (M : ℕ) (u : Marker.Tag ι A) : Score (tagRow G ι A M).bdl.Cut :=
  (G.flag 1 (u.amp N.gen M 1)).toScore

section
variable [G.Sound]

theorem tagScore_clear (M : ℕ) (u : Marker.Tag ι A) :
    (tagRow G ι A M).bdl.ClearRay (tagScore G M u) := by
  let := G.blue
  exact unitClear _ _ (height_amp (N.world Empty.elim) u _ zero_le_one)

def tagEnergy (N : Sky finiteKit R) (M : ℕ) (u : Marker.Tag ι A) : ℝ :=
  dist (u.amp N.gen M 1) 0 ^ 2

theorem tagScore_law (M : ℕ) (u : Marker.Tag ι A) :
    (tagScore G M u).law = gaussianReal 0 (tagEnergy N M u).toNNReal := by
  unfold tagScore tagEnergy
  rw [G.law_flag, show (1:PosReal).val = 1 from rfl, one_mul]

omit [G.Sound] in
theorem tagScore_pair (M : ℕ) (u v : Marker.Tag ι A) :
    (tagScore G M u).pair (tagScore G M v) = pairing (u.amp N.gen M 1) (v.amp N.gen M 1) := by
  unfold tagScore
  rw [← Score2.pairing_eq, G.pairing_flag, show (1:PosReal).val = 1 from rfl, one_mul]

end


variable {u v : Marker.Tag ι A}

theorem tagScore_cross {M} (hc : u.Cross v) :
    0 ≤ (tagScore G M u).pair (tagScore G M v) := by
  rw [tagScore_pair]
  exact hc.amp_nonneg ..

theorem tagScore_cover {M} (hu : u.Valid) (hc : u.Covers v) :
    (tagScore G M u).pair (tagScore G M v) = tagEnergy N M v := by
  rw [tagScore_pair]
  exact hc.amp_eq _ _ hu

omit [R.Coherent] [Arith.HaveSys] in
theorem tagEnergy_le (hr : HasRate N.gen 1) {M d} (hu : u.Valid) (hs : u.Small d) :
    tagEnergy N M u ∈ Set.Icc 0 (d:ℝ) :=
  ⟨sq_nonneg _, hs.dist_amp_le hu hr⟩


variable {S : OpenSubgroup (AbsGal ℚ)}
  {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

omit [R.Coherent] [Arith.HaveSys] in
theorem denominator_pos (hr : HasRate N.gen 1) {B M : ℕ} (hB : 0 < B) (hM : 0 < M) :
    0 < Marker.Tag.denominator N.gen (Word L B) M := by
  have hp : 1 < ((resChar L).val : ℝ) := by exact_mod_cast (resChar L).prop.one_lt
  have : Nontrivial (Word L B) := by
    refine ⟨Word.mk B 1, 0, fun h => ?_⟩
    have h1 := (Word.mk_eq_zero.mp h)
    simpa using h1.trans_lt (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp hB.ne'))
  exact Marker.Tag.denominator_pos _ hr zero_lt_one hM

omit [R.Coherent] [Arith.HaveSys] in
theorem tagEnergy_one (hr : HasRate N.gen 1) {B M} (hB : 0 < B) (hM : 0 < M)
    {m : Marker ι L} (hm : m.Valid) : tagEnergy N M (m.tag B) = 1 :=
  (hm.unit _).dist_amp (denominator_pos hr hB hM)


theorem raw_byTag (mark : S → Marker ι L) (B M) :
    (raw G mark B M).ByTag mark B :=
  fun h => congrArg (tagScore G M) h

theorem raw_basic [G.Sound] (hr : HasRate N.gen 1) {mark : S → Marker ι L}
    (hm : Probe.Marking.Basic mark) {B M} (hB : 0 < B) (hM : 0 < M) :
    (raw G mark B M).Basic where
  neutral := G.neutral ..
  unit := G.dim ..
  clear g := tagScore_clear G M ((mark g).tag B)
  law g := (tagScore_law G M ((mark g).tag B)).trans (by
    rw [tagEnergy_one hr hB hM (hm.valid g), Real.toNNReal_one])
  chord hc g := tagScore_cross G ((hm.chord hc g).tag (hm.valid _) (hm.valid _) _)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
