module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Bars
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Profile

/-!
# From images in windows to a full submodule

For trivial motion. Suppose, at a fixed lattice, a compatible system of image cuts
in windows of increasing depth has exact linear growth, and passes to suffixes.
Translate to a full profile, hence get a full submodule.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Tower
open Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR

variable {H : Stage} {u : ℝ} {hu : 0 < u} {T : Tower (H.trivialMotion u hu)}

structure BaseProfile (R : T.Lat) where
  C (d : ℝ) : (R.window (R.down d)).Cut
  slope : ℝ
  len_C {d} (hd : 0 ≤ d) : len (C d) = d * slope
  right {a b} (h : a ≤ b) : (Lat.trim le_rfl (R.down_anti h)).map (C b) = C a
  suffix_mem {d s} (hd : 0 ≤ d) (hs : 0 ≤ s) (x : R.sg)
      (hx : R.cls (R.down d) x ∈ C d) :
    R.cls (R.down (d+s)) ⟨T.roll s x, R.rolls hs x.property⟩ ∈ C (d+s)

namespace BaseProfile

variable {R : T.Lat} (P : BaseProfile R) {a b c : ℝ}

private theorem shift_le (R : T.Lat) (a b : ℝ) : (R.down (b-a)).down a ≤ R.down b := by
  rw [Lat.down_down,sub_add_cancel]

private def shift (R : T.Lat) (a b : ℝ) :
    R.window (R.down (b-a)) ⟶ₒ (R.down a).window (R.down b) :=
  ⟨_, Lat.semi_shiftWin a (le_refl (R.down a)) (shift_le R a b)⟩

private theorem shift_inj : Function.Injective (shift R a b) := by
  unfold shift
  exact (Lat.trim_inj (le_refl (R.down a)) (shift_le R a b)
    (by rw [Lat.down_down,sub_add_cancel]; exact inf_le_right)).comp
    (R.rollWin (R.down (b-a)) a).injective

private theorem shift_cls (x : R.sg) :
    shift R a b (R.cls (R.down (b-a)) x) =
      (R.down a).cls (R.down b) ⟨T.roll a x,Lat.roll_mem_down.mpr x.property⟩ :=
  Lat.shiftWin_cls a le_rfl (shift_le R a b) x

private def image (a b) := (shift R a b).map (P.C (b-a))

private theorem len_image (h : a ≤ b) : len (P.image a b) = (b-a)*P.slope := by
  rw [image,Obj.Hom.len_map_of_injective shift_inj,P.len_C (sub_nonneg.mpr h)]

private theorem roll_mem (x : R.sg) :
    (R.down a).cls (R.down b) ⟨T.roll a x,Lat.roll_mem_down.mpr x.property⟩ ∈ P.image a b ↔
      R.cls (R.down (b-a)) x ∈ P.C (b-a) := by
  rw [← shift_cls,image,← Obj.Hom.mem_comap,Obj.Hom.comap_map_of_injective shift_inj]

private theorem right_image (a : ℝ) (h : c ≤ b) :
    (Lat.trim le_rfl (R.down_anti h)).map (P.image a b) = P.image a c := by
  rw [image,image, ← P.right (sub_le_sub_right h a), ← Obj.Hom.comp_map, ← Obj.Hom.comp_map]
  congr 1
  apply Obj.Hom.ext
  intro z
  obtain ⟨x,rfl⟩ := R.cls_surj _ z
  rw [Obj.Hom.comp_apply,Obj.Hom.comp_apply,shift_cls,Lat.trim_cls,Lat.trim_cls,shift_cls]

private theorem left_le (h : c ≤ a) (hab : a ≤ b) :
    P.image a b ≤ (Lat.trim (R.down_anti h) le_rfl).comap (P.image c b) := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := Obj.Hom.mem_map.mp hz
  obtain ⟨x,rfl⟩ := R.cls_surj _ y
  rw [Obj.Hom.mem_comap,shift_cls,Lat.trim_cls]
  have hs := sub_nonneg.mpr h
  have e := P.suffix_mem (sub_nonneg.mpr hab) hs x hy
  rw [show b-a+(a-c) = b-c by ring] at e
  have k := (P.roll_mem (a := c) (b := b) ⟨T.roll (a-c) x,R.rolls hs x.property⟩).mpr e
  convert k using 1
  congr 2
  dsimp
  rw [roll_roll,sub_add_cancel]

variable [H.Full]

private theorem left_image (h : c ≤ a) (b) :
    (Lat.trim (R.down_anti h) le_rfl).comap (P.image c b) = P.image a b := by
  rcases le_total b a with e|hab
  · ext z
    obtain ⟨x,rfl⟩ := (R.down a).cls_surj _ z
    rw [(Lat.cls_eq_zero ..).mpr (R.down_anti e x.property)]
    exact iff_of_true (Cut.zero_mem _) (Cut.zero_mem _)
  symm
  have le := P.left_le h hab
  refine eq_of_len_eq le ((len_mono le).antisymm ?_)
  let f := Lat.trim (R.down_anti h) (le_refl (R.down b))
  let g := Lat.trim (le_refl (R.down c)) (R.down_anti hab)
  have fg : f.range ≤ g.ker := by
    intro z hz
    obtain ⟨y,rfl⟩ := Obj.Hom.mem_range.mp hz
    obtain ⟨x,rfl⟩ := (R.down a).cls_surj _ y
    unfold f g
    rw [Obj.Hom.mem_ker,Lat.trim_cls,Lat.trim_cls,Lat.cls_eq_zero]
    exact x.property
  rw [← Obj.Hom.len_map_of_injective (f := f) (Lat.trim_inj _ _ inf_le_right) (f.comap _),
    Obj.Hom.map_comap,inf_comm]
  refine (len_mono (inf_le_inf_left _ fg)).trans ?_
  have e := g.rank (P.image c b)
  unfold g at e
  rw [P.right_image _ hab,P.len_image h,P.len_image (h.trans hab)] at e
  rw [P.len_image hab]
  unfold g
  linarith

private def profile : Profile R where
  C := P.image
  right a _ _ h := P.right_image a h
  left := P.left_image

private theorem good_roll (x : R.sg) (a) :
    P.profile.Good (T.roll a x) ↔ ∀ d, R.cls (R.down d) x ∈ P.C d := by
  constructor
  · intro h d
    have k := (P.roll_mem x).mp (h a (Lat.roll_mem_down.mpr x.property) (d+a))
    rwa [add_sub_cancel_right] at k
  · intro h
    exact Profile.good_of_one _ _ (Lat.roll_mem_down.mpr x.property) fun b =>
      (P.roll_mem x).mpr (h _)

private theorem good_stable (s : ℝ) {z} (h : P.profile.Good z) :
    P.profile.Good (T.roll s z) := by
  obtain ⟨a,ha⟩ := (R.ev_mem_down z).exists
  obtain ⟨x,rfl⟩ := (T.roll a).surjective z
  rw [roll_roll]
  let y : R.sg := ⟨x,Lat.roll_mem_down.mp ha⟩
  exact (P.good_roll y _).mpr ((P.good_roll y a).mp h)

/-- Realization with the prescribed cuts on all base windows. -/
theorem exists_sub : ∃ U : T.Sub, ∀ d, U.cut R (R.down d) = P.C d := by
  let G := P.profile.realize
  let U : T.Sub := ⟨G.sg,G.adm,G.closed,fun s _ h => P.good_stable s h⟩
  refine ⟨U, fun d => ?_⟩
  change G.cut _ _ = _
  ext z
  obtain ⟨x,rfl⟩ := R.cls_surj _ z
  have e := P.roll_mem (a := 0) (b := d) x
  rw [show P.image 0 d = G.cut (R.down 0) (R.down d) from
    (P.profile.realize_cut ..).symm,sub_zero] at e
  have e' : ∀ (h : (x.val : T) ∈ R.down 0), (R.down 0).cls (R.down d) ⟨_,h⟩ ∈
      G.cut (R.down 0) (R.down d) ↔ R.cls (R.down d) x ∈ P.C d := fun _ => by simpa using e
  rw [Lat.down_zero] at e'
  exact e' x.property

end BaseProfile
end OAI.NumberTheory.ShaFiniteness.Tower
