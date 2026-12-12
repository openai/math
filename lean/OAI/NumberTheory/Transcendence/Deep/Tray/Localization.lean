module

public import OAI.NumberTheory.Transcendence.Deep.Tray.ExtendLog
public import OAI.NumberTheory.Transcendence.Deep.CDGA.Localization
public import OAI.NumberTheory.Transcendence.Deep.Tray.LocalizationPD

/-!
# Localization of trays

At a multiplicative system of degree zero:
* `Frame.Hom.IsLocFrame` says localization as a weak GA (see
  `CDGA.Localization`) with extended filtration.
* `Tray.Hom.IsLocTray` imposes additionally strictness on log structures.
* Localizations have the expected universal mapping property.
* Localizations of frames always exist.
* If safe and at the given level, localizations of trays exist.
  (We need the Jacobson radical condition to survive.)

The constructions are concrete: localize the CDGA, extend the filtration
as dg ideals, use ordinary localization of divided powers, then the
associated log structure. For control of the extended ideals we can
test on the localization of a quotient CDGA.
-/

public section

namespace OAI.NumberTheory.Transcendence

universe u

lemma CDGA.DGIdeal.smul_unit_mem {A : CDGA} (I : A.DGIdeal)
    {s : A.deg0} (hs : IsUnit s) {x : A} :
    s • x ∈ I ↔ x ∈ I := by
  refine ⟨fun hx => ?_, I.smul_mem s⟩
  simpa [← mul_smul] using I.smul_mem (↑hs.unit⁻¹) hx

namespace GA.Hom.IsLoc

open CDGA

variable {A B : CDGA} {f : A.Hom B} {S : Submonoid A.deg0}
  (h : f.IsLoc S) {I : A.DGIdeal}
include h

lemma f_mem_map {x : A} :
    f.f x ∈ I.map f ↔ ∃ s : S, (s : A.deg0) • x ∈ I := by
  constructor
  · intro hx
    obtain ⟨C, g, hg⟩ := CDGA.exists_isLoc I.quot (S.map I.π.f0)
    obtain ⟨k, e⟩ := h.exists_lift_cdga (g.comp I.π)
      (fun s => hg.inverts ⟨_, s, s.property, rfl⟩)
    have r (z) : k.f (f.f z) = g.f (I.π.f z) := CDGA.Hom.congr_f e z
    have le : I.map f ≤ k.ker := DGIdeal.map_le.mpr fun z hz =>
      DGIdeal.mem_comap.mpr (CDGA.Hom.mem_ker.mpr (by rw [r, I.π_zero.mpr hz, map_zero]))
    have w : g.f (I.π.f x) = g.f 0 := by
      rw [← r, map_zero]
      exact CDGA.Hom.mem_ker.mp (le hx)
    obtain ⟨⟨_, s, hs, rfl⟩, eq⟩ := hg.exists_of_eq w
    rw [smul_zero] at eq
    exact ⟨⟨s, hs⟩, I.π_zero.mp ((I.π.map_smul ..).trans eq)⟩
  · rintro ⟨s, hs⟩
    apply ((I.map f).smul_unit_mem (h.inverts s)).mp
    rw [← f.map_smul]
    exact DGIdeal.mem_map_of_mem f hs

private lemma scale_mem_map {y : B} (hy : y ∈ I.map f)
    {x : A} {s : S} (e : f.f0 s • y = f.f x) :
    ∃ t : S, (t : A.deg0) • x ∈ I ∧
      ∃ u : S, f.f0 u • y = f.f ((t : A.deg0) • x) := by
  obtain ⟨t, ht⟩ := h.f_mem_map.mp (e ▸ (I.map f).smul_mem (f.f0 s) hy)
  exact ⟨t, ht, t * s, by rw [Submonoid.coe_mul, map_mul, mul_smul, e, f.map_smul]⟩

lemma mem_map {y : B} :
    y ∈ I.map f ↔ ∃ x ∈ I, ∃ s : S, f.f0 s • y = f.f x := by
  constructor
  · intro hy
    obtain ⟨x, s, e⟩ := h.surj y
    obtain ⟨_, ht, he⟩ := h.scale_mem_map hy e
    exact ⟨_, ht, he⟩
  · rintro ⟨x, hx, s, e⟩
    exact ((I.map f).smul_unit_mem (h.inverts s)).mp (e.symm ▸ DGIdeal.mem_map_of_mem f hx)

lemma mem_map_deg {i : ℤ} {y : B}
    (hy : y ∈ I.map f) (hd : y ∈ B.deg i) :
    ∃ x ∈ I, x ∈ A.deg i ∧ ∃ s : S, f.f0 s • y = f.f x := by
  obtain ⟨x, hx, s, e⟩ := h.surj_deg hd
  obtain ⟨_, ht, he⟩ := h.scale_mem_map hy e
  exact ⟨_, ht, A.deg0_smul_mem _ hx, he⟩

lemma mem_map_deg0 {y : B.deg0} (hy : y ∈ (I.map f).deg0) :
    ∃ x ∈ I.deg0, ∃ c, y = c * f.f0 x := by
  obtain ⟨x, hx, hd, s, e⟩ := h.mem_map_deg hy y.property
  have w : f.f0 s * y = f.f0 ⟨x, hd⟩ := GA.Piece.ext e
  have hu : IsUnit (f.f0 s) := h.inverts s
  exact ⟨⟨x, hd⟩, hx, ↑hu.unit⁻¹, by rw [← w, ← mul_assoc, hu.val_inv_mul, one_mul]⟩

lemma deg0_map (I : A.DGIdeal) : (I.map f).deg0 = I.deg0.map f.f0 := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x, hx, c, rfl⟩ := h.mem_map_deg0 hy
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hx)
  · exact Ideal.map_le_iff_le_comap.mpr (fun _ hx => DGIdeal.mem_map_of_mem f hx)

lemma nonneg (hn : A.Nonneg) : B.Nonneg := by
  intro i hi
  apply bot_unique
  intro y hy
  obtain ⟨x, hx, s, e⟩ := h.surj_deg hy
  rw [hn i hi] at hx
  exact (h.inverts s).smul_eq_zero.mp (by rw [e, show x = 0 from hx, map_zero])

end GA.Hom.IsLoc

lemma CDGA.chain_dpow_mul (A : CDGA) {I : Ideal A.deg0}
    (p : DividedPowers I) {n : ℕ} {x} (hx : x ∈ I) (c : A.deg0)
    (e : A.d (p (n + 1) x) = p n x • A.d x) :
    A.d (p (n + 1) (c * x)) = p n (c * x) • A.d (c * x : A.deg0) := by
  have dc : A.d (c ^ (n + 1) : A.deg0) =
      ((n.succ : A.deg0) * c ^ n) • A.d c :=
    A.d_pow_deg0 c _
  have px := p.mul_dpow (m := n) (n := 1) hx
  rw [p.dpow_one hx, Nat.choose_succ_self_right] at px
  rw [p.dpow_mul hx, A.d_mul_deg0, e, dc, p.dpow_mul hx, A.d_mul_deg0,
    smul_add, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
  rw [pow_succ, mul_right_comm (c ^ n) c, mul_assoc (c ^ n) _ x, px,
    mul_comm (p (n + 1) x), mul_comm _ (c ^ n), mul_assoc _ _ (p (n + 1) x)]

namespace Tray

namespace Frame.Hom

variable {A B C : Frame}

/-- Localization of frames: localization of dg rings with extended filtration. -/
structure IsLocFrame (f : A.Hom B) (S : Submonoid A.deg0) : Prop
    extends GA.Hom.IsLoc f.toGA S where
  F_eq (i) : B.F i = (A.F i).map f.toCDGA

namespace IsLocFrame

variable {f : A.Hom B} {S : Submonoid A.deg0} (h : f.IsLocFrame S)
include h

lemma f_mem_F {i x} :
    f.f x ∈ B.F i ↔ ∃ s : S, (s : A.deg0) • x ∈ A.F i := by
  rw [h.F_eq, h.f_mem_map]

lemma mem_F {i y} :
    y ∈ B.F i ↔ ∃ x ∈ A.F i, ∃ s : S, f.f0 s • y = f.f x := by
  rw [h.F_eq, h.mem_map]

lemma surj_F_deg {i y} (hy : y ∈ B.F i) {n} (hd : y ∈ B.deg n) :
    ∃ x ∈ A.F i, x ∈ A.deg n ∧ ∃ s : S, f.f0 s • y = f.f x := by
  rw [h.F_eq] at hy
  exact h.mem_map_deg hy hd

lemma F_deg0_eq (i : ℕ) :
    (B.F i).deg0 = (A.F i).deg0.map f.f0 := by rw [h.F_eq, h.deg0_map]

lemma J_eq : B.J = A.J.map f.f0 := h.F_deg0_eq 1

lemma at_level {L} (ha : A.At L) : B.At L := by
  intro i hi
  apply bot_unique
  intro y hy
  obtain ⟨x, hx, s, e⟩ := h.mem_F.mp hy
  exact (h.inverts s).smul_eq_zero.mp (by rw [e, ha.eq_zero hi hx, map_zero])

lemma cancel {a b : B.Hom C} (e : a.comp f = b.comp f) : a = b :=
  toCDGA_injective (CDGA.Hom.toGA_injective (h.ext (congrArg (·.toGA) e)))

/-- Universal property of frame localization. -/
lemma exists_lift_frame (g : A.Hom C) (hg : g.Inverts S) :
    ∃ k : B.Hom C, k.comp f = g := by
  obtain ⟨k, e⟩ := h.exists_lift_cdga g.toCDGA hg
  have hp : DividedPowers.IsDPMorphism B.pd C.pd k.f0 := by
    apply DividedPowers.IsDPMorphism.of_comp _ _ _ f.f0 k.f0 h.J_eq f.isDPMorphism
    rw [show k.f0.comp f.f0 = g.f0 from congrArg (·.f0) e]
    exact g.isDPMorphism
  refine ⟨{
    toCDGA := k
    map_dpow _ _ hx := (hp.dpow_comp _ hx).symm
    map_F := ?_
  }, toCDGA_injective e⟩
  intro i
  change B.F i ≤ (C.F i).comap k
  rw [h.F_eq, CDGA.DGIdeal.map_le, ← CDGA.DGIdeal.comap_comp, e]
  exact fun x hx => g.map_F hx

end IsLocFrame
end Frame.Hom

open CDGA (DGIdeal)

/-- Existence of frame localization. -/
lemma Frame.exists_isLocFrame (A : Frame.{u}) (S : Submonoid A.deg0) :
    ∃ B : Frame.{u}, ∃ f : A.Hom B, f.IsLocFrame S := by
  obtain ⟨B, f, h⟩ := CDGA.exists_isLoc A S
  let F i := (A.F i).map f
  obtain ⟨p, hp⟩ : ∃ p : DividedPowers (F 1).deg0,
      DividedPowers.IsDPMorphism A.pd p f.f0 :=
    letI := f.f0.toAlgebra
    have := h.localization
    exists_localized_pd S A.pd (h.deg0_map (A.F 1))
  have base {i x} (hx : x ∈ (A.F i).deg0) : f.f0 x ∈ (F i).deg0 :=
    DGIdeal.mem_map_of_mem f hx
  refine ⟨{
    toCDGA := B
    nonneg := h.nonneg A.nonneg
    F := F
    F_zero := ?_
    F_anti := fun _ _ le => DGIdeal.map_mono (A.F_anti le)
    F_mul := ?_
    deg_F := ?_
    shadow := ?_
    pd := p
    F_dpow := ?_
    d_dpow := ?_
  }, {
    toCDGA := f
    map_F := DGIdeal.mem_map_of_mem f
    map_dpow _ _ hx := (hp.dpow_comp _ hx).symm
  }, h, fun _ => rfl⟩
  · apply top_unique
    intro y _
    obtain ⟨x, s, e⟩ := h.surj y
    exact h.mem_map.mpr ⟨x, by simp, s, e⟩
  · intro i j y z hy hz
    obtain ⟨x, hx, s, e⟩ := h.mem_map.mp hy
    obtain ⟨w, hw, t, d⟩ := h.mem_map.mp hz
    exact h.mem_map.mpr ⟨_, A.F_mul hx hw, s * t, by
      rw [Submonoid.coe_mul, map_mul, ← smul_mul_smul_comm, e, d, map_mul]⟩
  · intro i y hy
    obtain ⟨x, hx, s, e⟩ := h.surj_deg hy
    exact h.mem_map.mpr ⟨_, A.deg_F hx, s, e⟩
  · intro y
    obtain ⟨x, s, e⟩ := h.surj y
    obtain ⟨a, ha⟩ := A.shadow x
    obtain ⟨b, hb⟩ := (h.inverts s).smul_bijective.surjective (f.f0 a)
    exact ⟨b, h.mem_map.mpr ⟨_, ha, s, by
      rw [smul_sub, e, map_sub, show f.f0 s • (b : B) = f.f a from congrArg GA.Piece.val hb]⟩⟩
  · intro i y n hi hy
    obtain ⟨x, hx, c, rfl⟩ := h.mem_map_deg0 hy
    have hx' : x ∈ A.J := A.F_anti hi hx
    rw [p.dpow_mul (base hx'), hp.dpow_comp _ hx']
    exact Ideal.mul_mem_left _ _ (base (A.F_dpow n hi hx))
  · intro n y hy
    obtain ⟨x, hx, c, rfl⟩ := h.mem_map_deg0 hy
    apply B.chain_dpow_mul p (base hx)
    rw [hp.dpow_comp _ hx, hp.dpow_comp _ hx,
      f.coe_f0, f.coe_f0, ← f.map_d, ← f.map_d, A.d_dpow n hx, f.map_smul]

namespace Hom

variable {A B C : Tray}

/-- Localization of trays: localization of frames, strict on log. -/
structure IsLocTray (f : A.Hom B) (S : Submonoid A.deg0) : Prop
    extends Frame.Hom.IsLocFrame f.toFrame S where
  strict : f.log.IsStrict

variable {f : A.Hom B} {S : Submonoid A.deg0} (h : f.IsLocTray S)
include h

lemma IsLocTray.cancel {a b : B.Hom C} (e : a.comp f = b.comp f) : a = b :=
  strict_ext h.strict (h.toIsLocFrame.cancel (congrArg toFrame e)) e

lemma IsLocTray.exists_lift (g : A.Hom C) (hg : g.Inverts S) :
    ∃ k : B.Hom C, k.comp f = g := by
  obtain ⟨k, e⟩ := h.exists_lift_frame g.toFrame hg
  exact ⟨_, desc_comp h.strict g k e⟩

end Hom

/-- Existence of tray localization. -/
lemma exists_isLocTray (A : Tray.{u}) (S : Submonoid A.deg0)
    {L} (hs : A.Safe L) (ha : A.At L) :
    ∃ B : Tray.{u}, ∃ f : A.Hom B, f.IsLocTray S := by
  obtain ⟨B, f, h⟩ := Frame.exists_isLocFrame A S
  have ok := (hs.map f).unitOK (h.at_level ha)
  exact ⟨_, A.toExtend f ok, h, A.toExtend_strict ..⟩

end Tray
end OAI.NumberTheory.Transcendence
