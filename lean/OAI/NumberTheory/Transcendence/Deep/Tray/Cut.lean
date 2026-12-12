module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Basic
import Mathlib.RingTheory.DividedPowers.SubDPIdeal

/-!
# Cutting the filtration of a tray frame

`Frame.Hom.IsCut` says the target is obtained by killing all filtration
degrees from level `L` on, retaining the quotient degree pieces and
filtration. The target has the expected universal property.

The canonical such quotient is `toCut : T → cut T L`.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tray.Frame

open CDGA Function

variable {A T S : Frame} {L L' : ℕ∞}

@[expose] public section

/-- Filtration on the extended naturals; zero at top by convention. -/
def EF (T : Frame) : ℕ∞ → T.toCDGA.DGIdeal := ENat.recTopCoe ⊥ T.F

section
variable (T)

@[simp] lemma EF_top : T.EF ⊤ = ⊥ := rfl

@[simp] lemma EF_coe (i : ℕ) : T.EF i = T.F i := rfl

@[simp] lemma EF_zero : T.EF 0 = ⊤ := T.F_zero

@[simp] lemma EF_one : T.EF 1 = T.F 1 := rfl

lemma EF_anti : Antitone T.EF := by
  intro i j h
  induction j using ENat.recTopCoe with
  | top => simp
  | coe j =>
    induction i using ENat.recTopCoe with
    | top => simp at h
    | coe i => exact T.F_anti (by exact_mod_cast h)

lemma at_iff : T.At L ↔ T.EF L = ⊥ := by
  induction L using ENat.recTopCoe with
  | top => simp
  | coe => exact T.at_coe _

end

lemma At.EF (ha : T.At L) : T.EF L = ⊥ := T.at_iff.mp ha

lemma EF_pd {x : T.deg0} {n : ℕ} (hn : n ≠ 0)
    (hx : x ∈ (T.EF L).deg0) : T.pd n x ∈ (T.EF L).deg0 := by
  induction L using ENat.recTopCoe with
  | top =>
    obtain rfl : x = 0 := GA.Piece.ext hx
    rw [T.pd.dpow_eval_zero hn]
    exact zero_mem _
  | coe i =>
    rcases i with _|i
    · simp
    exact T.F_anti (Nat.le_mul_of_pos_right _ (by omega : 0 < n))
      (T.F_dpow n (Nat.succ_pos i) hx)

namespace Hom

lemma map_EF (φ : T.Hom S) {x} (hx : x ∈ T.EF L) : φ.f x ∈ S.EF L := by
  induction L using ENat.recTopCoe with
  | top =>
    obtain rfl : x = 0 := hx
    simp
  | coe => exact φ.map_F hx

lemma EF_le_ker (φ : T.Hom S) (ha : S.At L) : T.EF L ≤ φ.ker :=
  fun x hx => show φ.f x ∈ (⊥ : S.toCDGA.DGIdeal) from ha.EF ▸ φ.map_EF hx

/-- The target is the quotient by `T.EF L`. -/
structure IsCut (φ : T.Hom S) (L : ℕ∞) : Prop extends GA.Hom.Onto φ.toGA where
  level : S.At L
  mem_EF {i x} : i ≤ L → φ.f x ∈ S.EF i → x ∈ T.EF i

namespace IsCut
variable {φ : T.Hom S} (h : φ.IsCut L)
include h

lemma mem_EF_iff {i x} (hi : i ≤ L) : φ.f x ∈ S.EF i ↔ x ∈ T.EF i :=
  ⟨h.mem_EF hi, φ.map_EF⟩

lemma mem_F_iff {i : ℕ} {x} (hi : (i : ℕ∞) ≤ L) : φ.f x ∈ S.F i ↔ x ∈ T.F i :=
  h.mem_EF_iff hi

lemma mem_F0_iff {i : ℕ} {x} (hi : (i : ℕ∞) ≤ L) :
    φ.f0 x ∈ (S.F i).deg0 ↔ x ∈ (T.F i).deg0 :=
  h.mem_F_iff hi

lemma mem_J_iff {x} (hl : 1 ≤ L) : φ.f0 x ∈ S.J ↔ x ∈ T.J :=
  h.mem_F0_iff hl

lemma eq_zero {x} : φ.f x = 0 ↔ x ∈ T.EF L := by
  rw [← h.mem_EF_iff le_rfl, h.level.EF]; rfl

lemma eq {x y} : φ.f x = φ.f y ↔ x - y ∈ T.EF L := by
  rw [← sub_eq_zero, ← map_sub, h.eq_zero]

lemma ker : φ.ker = T.EF L := DGIdeal.ext fun _ => h.eq_zero

lemma eq_zero0 {x} : φ.f0 x = 0 ↔ x ∈ (T.EF L).deg0 :=
  GA.Piece.val_eq_zero.symm.trans h.eq_zero

lemma lifts_F {i y} (hy : y ∈ S.F i) : ∃ x ∈ T.F i, φ.f x = y := by
  rcases le_total (i : ℕ∞) L with hi | hi
  · obtain ⟨x, rfl⟩ := h.surjective y
    exact ⟨x, h.mem_EF hi hy, rfl⟩
  · rw [h.level.eq_zero hi hy]
    exact ⟨0, zero_mem _, map_zero _⟩

lemma lifts_F_deg {i j y} (hy : y ∈ S.F i) (hd : y ∈ S.deg j) :
    ∃ x ∈ T.F i, x ∈ T.deg j ∧ φ.f x = y := by
  rcases le_total (i : ℕ∞) L with hi | hi
  · obtain ⟨x, hx, rfl⟩ := h.lifts hd
    exact ⟨x, h.mem_EF hi hy, hx, rfl⟩
  · rw [h.level.eq_zero hi hy]
    exact ⟨0, zero_mem _, zero_mem _, map_zero _⟩

lemma lifts_F0 {i y} (hy : y ∈ (S.F i).deg0) : ∃ x ∈ (T.F i).deg0, φ.f0 x = y := by
  obtain ⟨x, hx, hd, e⟩ := h.lifts_F_deg hy y.property
  exact ⟨⟨x, hd⟩, hx, GA.Piece.ext e⟩

lemma lifts_J {y} (hy : y ∈ S.J) : ∃ x ∈ T.J, φ.f0 x = y := h.lifts_F0 hy

lemma unitOK (hu : T.UnitOK) : S.UnitOK := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := h.lifts_J hy
  simpa using (hu hx).map φ.f0

lemma cancel {g g' : S.Hom A} : g.comp φ = g'.comp φ ↔ g = g' := by
  refine ⟨fun e => ext fun y => ?_, fun e => e ▸ rfl⟩
  obtain ⟨x, rfl⟩ := h.surjective y
  exact congr_f e x

section
variable (ψ : T.Hom A) (ha : A.At L)
include ha

lemma le_ker : φ.ker ≤ ψ.ker := h.ker.le.trans (ψ.EF_le_ker ha)

/-- Descent. -/
def lift : S.Hom A where
  toCDGA := φ.toCDGA.desc h.toOnto ψ.toCDGA (h.le_ker ψ ha)
  map_F hy := by
    obtain ⟨x, hx, rfl⟩ := h.lifts_F hy
    rw [CDGA.Hom.desc_f]
    exact ψ.map_F hx
  map_dpow n y hy := by
    have e (x : T.deg0) :
        (φ.toCDGA.desc h.toOnto ψ.toCDGA (h.le_ker ψ ha)).f0 (φ.f0 x) = ψ.f0 x :=
      GA.Piece.ext (CDGA.Hom.desc_f h.toOnto ψ.toCDGA (h.le_ker ψ ha) x)
    obtain ⟨x, hx, rfl⟩ := h.lifts_J hy
    rw [← φ.map_dpow n hx, e, e, ψ.map_dpow n hx]

@[simp] lemma lift_comp : (h.lift ψ ha).comp φ = ψ :=
  toCDGA_injective (CDGA.Hom.desc_comp _ _ _)

@[simp] lemma lift_f (x) : (h.lift ψ ha).f (φ.f x) = ψ.f x :=
  congr_f (h.lift_comp ψ ha) x

@[simp] lemma lift_f0 (x) : (h.lift ψ ha).f0 (φ.f0 x) = ψ.f0 x :=
  congr_f0 (h.lift_comp ψ ha) x

end

lemma isoFrame (ha : T.At L) : φ.IsoFrame := by
  refine Hom.isoFrame (h.lift_comp (id T) ha) (h.cancel.mp ?_)
  rw [comp_assoc, lift_comp, comp_id, id_comp]

lemma of_comp {g : S.Hom A} (k : (g.comp φ).IsCut L') : g.IsCut L' where
  level := k.level
  mem_EF {i y} hi hy := by
    obtain ⟨x, rfl⟩ := h.surjective y
    exact φ.map_EF (k.mem_EF hi hy)
  surjective z := by
    obtain ⟨x, rfl⟩ := k.surjective z
    exact ⟨_, rfl⟩
  lifts hz := by
    obtain ⟨x, hx, rfl⟩ := k.lifts hz
    exact ⟨_, φ.map_mem hx, rfl⟩

omit h in
lemma comp {g : S.Hom A} (k : g.IsCut L') (h : φ.IsCut L) (le : L' ≤ L) :
    (g.comp φ).IsCut L' where
  toOnto := k.toOnto.comp h.toOnto
  level := k.level
  mem_EF hi hx := h.mem_EF (hi.trans le) (k.mem_EF hi hx)

lemma comp_iff {g : S.Hom A} (le : L' ≤ L) : (g.comp φ).IsCut L' ↔ g.IsCut L' :=
  ⟨h.of_comp, fun k => k.comp h le⟩

end IsCut

lemma IsoFrame.mem_EF_iff {φ : T.Hom S} (h : φ.IsoFrame) {x} :
    φ.f x ∈ S.EF L ↔ x ∈ T.EF L :=
  ⟨fun hx => by simpa using (φ.symm h).map_EF hx, φ.map_EF⟩

lemma IsoFrame.isCut {φ : T.Hom S} (h : φ.IsoFrame) (ha : T.At L) :
    φ.IsCut L :=
  ⟨h.toOnto, h.at_iff.mp ha, fun _ => h.mem_EF_iff.mp⟩

end Hom
end

/-! ## Construction -/

variable (T L)

section

local notation "Q" => DGIdeal.quot (EF T L)
local notation "q" => DGIdeal.π (EF T L)
local notation "hq" => DGIdeal.π_onto (EF T L)

private def cutF (i : ℕ) : (Q).DGIdeal := (T.F i).map q

private lemma cutF_mem {i y} : y ∈ T.cutF L i ↔ ∃ x ∈ T.F i, (q).f x = y :=
  DGIdeal.map_surjective_mem (hq).surjective

private lemma cutF_map {i x} (hx : x ∈ T.F i) : (q).f x ∈ T.cutF L i :=
  DGIdeal.mem_map_of_mem _ hx

private lemma cutF_high {i : ℕ} (hi : L ≤ i) : T.cutF L i = ⊥ := by
  refine le_bot_iff.mp (DGIdeal.map_le.mpr fun x hx => ?_)
  exact (T.EF L).π_zero.mpr (T.EF_anti hi hx)

private lemma cutF_low {i : ℕ} {x} (hi : (i : ℕ∞) ≤ L) :
    (q).f x ∈ T.cutF L i ↔ x ∈ T.F i :=
  DGIdeal.mem_map_iff (hq).surjective ((T.EF L).π_ker.le.trans (T.EF_anti hi))

private lemma cutF_low0 {i y} (hy : y ∈ (T.cutF L i).deg0) :
    ∃ x ∈ (T.F i).deg0, (q).f0 x = y := by
  rcases le_total (i : ℕ∞) L with hi | hi
  · obtain ⟨x, rfl⟩ := (hq).f0_surjective y
    exact ⟨x, (T.cutF_low L hi).mp hy, rfl⟩
  · rw [T.cutF_high L hi] at hy
    obtain rfl : y = 0 := GA.Piece.ext hy
    exact ⟨0, zero_mem _, map_zero _⟩

private lemma cutJ : (T.cutF L 1).deg0 = T.J.map (q).f0 := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := T.cutF_low0 L hy
    exact Ideal.mem_map_of_mem _ hx
  · exact Ideal.map_le_iff_le_comap.mpr (fun _ hx => T.cutF_map L hx)

private lemma cutDP : T.pd.IsSubDPIdeal (RingHom.ker (q).f0 ⊓ T.J) where
  isSubideal := inf_le_right
  dpow_mem _ hn _ hx :=
    ⟨(T.EF L).π_zero_deg0.mpr (EF_pd hn ((T.EF L).π_zero_deg0.mp hx.1)),
     T.pd.dpow_mem hn hx.2⟩

private def cutPD : DividedPowers (T.cutF L 1).deg0 :=
  DividedPowers.Quotient.OfSurjective.dividedPowers T.pd (hq).f0_surjective
    (T.cutJ L) (T.cutDP L)

private lemma cutPD_map (n : ℕ) {x} (hx : x ∈ T.J) :
    (q).f0 (T.pd n x) = T.cutPD L n ((q).f0 x) :=
  (DividedPowers.Quotient.OfSurjective.dpow_apply _ _ _ _ hx).symm

/-- Quotient by `T.EF L`. -/
public def cut : Frame where
  toCDGA := Q
  nonneg := (T.EF L).quot_nonneg T.nonneg
  F := T.cutF L
  F_zero := top_unique (fun y _ => by
    obtain ⟨x, rfl⟩ := (hq).surjective y
    exact T.cutF_map L (by simp))
  F_anti _ _ e := DGIdeal.map_mono (T.F_anti e)
  F_mul hx hy := by
    obtain ⟨_, hx', rfl⟩ := (T.cutF_mem L).mp hx
    obtain ⟨_, hy', rfl⟩ := (T.cutF_mem L).mp hy
    rw [← map_mul]
    exact T.cutF_map L (T.F_mul hx' hy')
  deg_F hy := by
    obtain ⟨x, hx, rfl⟩ := (hq).lifts hy
    exact T.cutF_map L (T.deg_F hx)
  shadow y := by
    obtain ⟨x, rfl⟩ := (hq).surjective y
    obtain ⟨a, ha⟩ := T.shadow x
    refine ⟨(q).f0 a, ?_⟩
    simpa using T.cutF_map L ha
  pd := T.cutPD L
  F_dpow n hi hy := by
    obtain ⟨x, hx, rfl⟩ := T.cutF_low0 L hy
    rw [← T.cutPD_map L n (T.F_anti hi hx)]
    exact T.cutF_map L (T.F_dpow n hi hx)
  d_dpow n _ hy := by
    obtain ⟨x, hx, rfl⟩ := T.cutF_low0 L hy
    rw [← T.cutPD_map L _ hx, ← T.cutPD_map L _ hx]
    simpa [(q).map_smul] using congrArg (q).f (T.d_dpow n hx)

/-- Canonical projection. -/
public def toCut : T.Hom (T.cut L) where
  toCDGA := q
  map_F hx := T.cutF_map L hx
  map_dpow n _ hx := T.cutPD_map L n hx

public lemma toCut_isCut : (T.toCut L).IsCut L where
  toOnto := hq
  level _ := T.cutF_high L
  mem_EF {i x} hi hx := by
    induction i using ENat.recTopCoe with
    | top =>
      rw [top_le_iff] at hi
      rw [← hi]
      exact (T.EF L).π_zero.mp hx
    | coe => exact (T.cutF_low L hi).mp hx

end

@[expose] public section

lemma cut_level : (T.cut L).At L := (T.toCut_isCut L).level

variable {T L}

namespace Hom

/-- Induced map on the quotient. -/
def cutMap (φ : T.Hom S) (le : L' ≤ L) : (T.cut L).Hom (S.cut L') :=
  (T.toCut_isCut L).lift ((S.toCut L').comp φ) ((S.cut_level L').mono le)

section
variable (φ : T.Hom S) (le : L' ≤ L)

@[simp] lemma cutMap_comp : (φ.cutMap le).comp (T.toCut L) = (S.toCut L').comp φ :=
  IsCut.lift_comp ..

@[simp] lemma cutMap_f (x) : (φ.cutMap le).f ((T.toCut L).f x) = (S.toCut L').f (φ.f x) :=
  congr_f (cutMap_comp φ le) x

@[simp] lemma cutMap_f0 (x) : (φ.cutMap le).f0 ((T.toCut L).f0 x) = (S.toCut L').f0 (φ.f0 x) :=
  congr_f0 (cutMap_comp φ le) x

end

@[simp] lemma id_cutMap (T : Frame) (L : ℕ∞) :
    (id T).cutMap (le_refl L) = id _ :=
  (T.toCut_isCut L).cancel.mp (by simp)

lemma comp_cutMap (ψ : S.Hom A) (φ : T.Hom S) {L''} (h : L'' ≤ L') (k : L' ≤ L) :
    (ψ.comp φ).cutMap (h.trans k) = (ψ.cutMap h).comp (φ.cutMap k) :=
  (T.toCut_isCut L).cancel.mp (by rw [cutMap_comp, comp_assoc, cutMap_comp,
    ← comp_assoc (ψ.cutMap _), cutMap_comp, comp_assoc])

end Hom
end
end OAI.NumberTheory.Transcendence.Tray.Frame
