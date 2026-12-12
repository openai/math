module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Localization
public import OAI.NumberTheory.Transcendence.Deep.Tray.Gr

/-!
# Cohomology of localized trays

* Full and filtered cohomology localize under localization of a tray
  at a submonoid of constants.
* Associated graded cohomology localizes at any degree-zero submonoid;
  here the residue ring itself acts.

We work with a submonoid of a specified scalar ring, mapping onto the
submonoid inverted (or onto its image in the residue ring, for gr).
We actually show termwise localization; for cohomology apply
`Cx.Hom.H_localized`.
-/

public section

namespace OAI.NumberTheory.Transcendence
namespace Cx.Hom

variable {X Y Z : Cx} {R : Type*} [CommRing R] [X.Scalar R] [Y.Scalar R] [Z.Scalar R]
    {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z} {k : X ⟶ₖ Z} {S : Submonoid R}

/-- Cohomology commutes with localization. -/
lemma H_localized (hf : f.Linear R)
    (h : ∀ i, IsLocalizedModule S (f.fLinear hf i)) (n : ℤ) :
    IsLocalizedModule S (f.HLinear hf n) := by
  have surj {i} (y : Y.E i) : ∃ x, ∃ s : S, (s : R) • y = f.f i x := by
    obtain ⟨⟨x, s⟩, e⟩ := IsLocalizedModule.surj S (f.fLinear hf i) y
    exact ⟨x, s, e⟩
  have inj {i} {x z} (e : f.f i x = f.f i z) :
      ∃ s : S, (s : R) • x = (s : R) • z :=
    IsLocalizedModule.exists_of_eq (S := S) (f := f.fLinear hf i) e
  constructor
  · intro s
    exact (Module.End.isUnit_iff _).mpr <| (Y.smulMap (s : R)).qiso_of_bijective
      (fun i => (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units (f.fLinear hf i) s)) n
  · intro b
    obtain ⟨y, hy, rfl⟩ := cl_surj b
    obtain ⟨x, s, e⟩ := surj y
    obtain ⟨t, ht⟩ := inj (show f.f _ (X.d rfl x) = f.f _ 0 by
      rw [← comm, ← e, map_zero]
      exact hy.smul _)
    have hx : X.Cycle ((t : R) • x) := (cycle_iff rfl _).mpr (by rw [d_smul, ht, smul_zero])
    refine ⟨(X.cl ((t : R) • x), t * s), ?_⟩
    change ((t : R) * s) • Y.cl y = f.H n _
    rw [H_cl _ hx, hf.map_smul, ← e, ← mul_smul, cl_smul _ hy]
  · intro a b hab
    obtain ⟨x, hx, rfl⟩ := cl_surj a
    obtain ⟨z, hz, rfl⟩ := cl_surj b
    change f.H n _ = f.H n _ at hab
    let r := sub_add_cancel n 1
    rw [H_cl _ hx, H_cl _ hz, cl_eq_cl (hx.map _) (hz.map _), bdry_iff r] at hab
    obtain ⟨y, hy⟩ := hab
    obtain ⟨w, s, e⟩ := surj y
    obtain ⟨t, ht⟩ := inj (show f.f n (X.d r w) = f.f n ((s : R) • (x - z)) by
      rw [← comm, ← e, d_smul, hy, hf.map_smul, map_sub])
    refine ⟨t * s, ?_⟩
    change ((t : R) * s) • X.cl x = ((t : R) * s) • X.cl z
    rw [← cl_smul _ hx, ← cl_smul _ hz, cl_eq_cl (hx.smul _) (hz.smul _), bdry_iff r]
    exact ⟨(t : R) • w, by rw [d_smul, ht, ← mul_smul, smul_sub]⟩

lemma H_localized_comp (hf : f.Linear R)
    (h : ∀ i, IsLocalizedModule S (f.fLinear hf i))
    (hg : g.Linear R) (q : g.Qiso)
    (e : g.comp f = k) (hk : k.Linear R) (n : ℤ) :
    IsLocalizedModule S (k.HLinear hk n) := by
  subst k
  have := H_localized hf h n
  let l := LinearEquiv.ofBijective (g.HLinear hg n) (q n)
  rw [show (g.comp f).HLinear hk n = l ∘ₗ f.HLinear hf n from ?_]
  · exact IsLocalizedModule.of_linearEquiv S _ _
  · have hh := DFunLike.congr_fun (comp_H g f n)
    exact LinearMap.ext hh

end Cx.Hom

namespace Tray

namespace Frame.Hom

variable {A B : Frame} {L : ℕ∞} {f : A.Hom B}

lemma IsCut.F_eq (h : f.IsCut L) (i : ℕ) :
    B.F i = (A.F i).map f.toCDGA := by
  apply le_antisymm _ (CDGA.DGIdeal.map_le.mpr (fun _ => f.map_F))
  intro y hy
  obtain ⟨x, hx, rfl⟩ := h.lifts_F hy
  exact CDGA.DGIdeal.mem_map_of_mem _ hx

namespace IsLocFrame

variable {S : Submonoid A.deg0} (h : f.IsLocFrame S)
include h

lemma EF_eq (L : ℕ∞) :
    B.EF L = (A.EF L).map f.toCDGA := by
  induction L using ENat.recTopCoe with
  | top =>
    simpa using (CDGA.DGIdeal.gc f.toCDGA).l_bot.symm
  | coe n => simpa using h.F_eq n

lemma cut (L : ℕ∞) :
    (f.cutMap (le_refl L)).IsLocFrame (S.map (A.toCut L).f0) where
  inverts := by
    rintro ⟨_, s, hs, rfl⟩
    simp only [cutMap_f0]
    exact (h.inverts ⟨s, hs⟩).map _
  surj y := by
    obtain ⟨y, rfl⟩ := (B.toCut_isCut L).surjective y
    obtain ⟨x, s, e⟩ := h.surj y
    exact ⟨(A.toCut L).f x, ⟨_, s, s.property, rfl⟩, by
      simp only [cutMap_f0, cutMap_f, ← GA.Hom.map_smul, e]⟩
  exists_of_eq {x z} e := by
    obtain ⟨x, rfl⟩ := (A.toCut_isCut L).surjective x
    obtain ⟨z, rfl⟩ := (A.toCut_isCut L).surjective z
    rw [cutMap_f, cutMap_f, (B.toCut_isCut L).eq, ← map_sub, h.EF_eq, h.f_mem_map] at e
    obtain ⟨s, hs⟩ := e
    exact ⟨⟨_, s, s.property, rfl⟩, by simpa only [← GA.Hom.map_smul,
      (A.toCut_isCut L).eq, ← smul_sub]⟩
  surj_deg hy := by
    obtain ⟨y, hd, rfl⟩ := (B.toCut_isCut L).lifts hy
    obtain ⟨x, hx, s, e⟩ := h.surj_deg hd
    exact ⟨_, (A.toCut L).map_mem hx, ⟨_, s, s.property, rfl⟩, by
      simp only [cutMap_f0, cutMap_f, ← GA.Hom.map_smul, e]⟩
  F_eq i := by
    rw [(B.toCut_isCut L).F_eq, (A.toCut_isCut L).F_eq, h.F_eq, ← CDGA.DGIdeal.map_comp,
      ← CDGA.DGIdeal.map_comp, ← comp_toCDGA, ← comp_toCDGA, cutMap_comp]

variable {R : Type*} [CommRing R] {M : Submonoid R}

/-- Specialized by matching the scalar action with that of denominators. -/
lemma localized_fil_of_smul {i : ℕ}
    [(A.fil i).cx.Scalar R] [(B.fil i).cx.Scalar R]
    (hf : (f.fil i).Linear R)
    (rel : M → S → Prop)
    (lm : ∀ m, ∃ s, rel m s)
    (ls : ∀ s, ∃ m, rel m s)
    (n : ℤ)
    (ha : ∀ m s, rel m s → ∀ x : (A.fil i).cx.E n,
      A.filVal ((m : R) • x) = (s : A.deg0) • A.filVal x)
    (hb : ∀ m s, rel m s → ∀ y : (B.fil i).cx.E n,
      B.filVal ((m : R) • y) = f.f0 s • B.filVal y) :
    IsLocalizedModule M ((f.fil i).fLinear hf n) where
  map_units m := by
    obtain ⟨s, r⟩ := lm m
    apply (Module.End.isUnit_iff _).mpr
    change Function.Bijective (fun y : (B.fil i).cx.E n => (m : R) • y)
    constructor
    · intro y z e
      apply B.filVal_injective
      rw [← (h.inverts s).smul_left_cancel, ← hb m s r, ← hb m s r]
      exact congrArg B.filVal e
    · intro y
      let a : B.deg0 := ↑(h.inverts s).unit⁻¹
      refine ⟨B.filMk (a • B.filVal y) (B.deg0_smul_mem _ (B.filVal_deg _))
        ((B.F i).smul_mem _ (B.filVal_mem _)), B.filVal_injective ?_⟩
      beta_reduce
      rw [hb m s r, filVal_filMk, ← mul_smul, (h.inverts s).mul_val_inv, one_smul]
  surj y := by
    obtain ⟨x, hx, hd, s, e⟩ := h.surj_F_deg (B.filVal_mem y) (B.filVal_deg y)
    obtain ⟨m, r⟩ := ls s
    exact ⟨(A.filMk x hd hx, m), B.filVal_injective ((hb m s r y).trans e)⟩
  exists_of_eq {x z} e := by
    obtain ⟨s, hs⟩ := h.exists_of_eq
      (show f.f (A.filVal x) = f.f (A.filVal z) from congrArg B.filVal e)
    obtain ⟨m, r⟩ := ls s
    exact ⟨m, A.filVal_injective ((ha m s r x).trans (hs.trans (ha m s r z).symm))⟩

variable {a : R →+* A.constants} {b : R →+* B.constants}
  (w : ∀ r, f.constants (a r) = b r)
  (hs : S = M.map (A.constants.subtype.comp a))
include hs

lemma localized_fil (i : ℕ) (n : ℤ) :
    letI := A.filScalar i a
    letI := B.filScalar i b
    IsLocalizedModule M
      ((f.fil i).fLinear (f.fil_semilinear (.id R) w i) n) := by
  let := A.filScalar i a
  let := B.filScalar i b
  subst S
  refine h.localized_fil_of_smul (M := M) _ (fun m s => (a m : A.deg0) = s)
    (fun m => ⟨⟨_, m, m.property, rfl⟩, rfl⟩)
    (fun ⟨_, m, hm, e⟩ => ⟨⟨m, hm⟩, e⟩) n ?_ ?_
  · intro m s e x; rw [← e]; rfl
  · intro m s e y
    rw [filVal_smul b]
    rw [← w, ← e]; rfl

lemma localized_cx (n : ℤ) :
    letI := A.scalar a
    letI := B.scalar b
    IsLocalizedModule M (f.cx.fLinear (f.linear w) n) := by
  let := A.scalar a
  let := B.scalar b
  let := A.filScalar 0 a
  let := B.filScalar 0 b
  let eA := LinearEquiv.ofBijective ((A.fil 0).ι.fLinear (R := R) (fun _ _ _ => rfl) n)
    (A.fil_zero_bijective n)
  let eB := LinearEquiv.ofBijective ((B.fil 0).ι.fLinear (R := R) (fun _ _ _ => rfl) n)
    (B.fil_zero_bijective n)
  let k := (f.fil 0).fLinear (f.fil_semilinear (.id R) w 0) n
  have : IsLocalizedModule M k := h.localized_fil w hs 0 n
  have := IsLocalizedModule.of_linearEquiv M k eB
  have e : f.cx.fLinear (f.linear w) n = (eB ∘ₗ k) ∘ₗ eA.symm := by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := eA.surjective x
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, eA.symm_apply_apply]
    rfl
  rw [e]
  exact IsLocalizedModule.of_linearEquiv_right M _ _

end IsLocFrame
end Frame.Hom

namespace Hom.IsLocTray

variable {A B : Tray} {f : A.Hom B} {S : Submonoid A.deg0}

lemma localized_gr (h : f.IsLocTray S)
    {R : Type*} [CommRing R] {a : R →+* A.res.A} {b : R →+* B.res.A}
    (w : ∀ r, f.res.ring (a r) = b r)
    {M : Submonoid R} (hs : S.map A.red0 = M.map a)
    (i : ℕ) (n : ℤ) :
    letI := A.grScalar i a
    letI := B.grScalar i b
    IsLocalizedModule M
      ((f.gr i).fLinear (f.gr_semilinear (.id R) w i) n) := by
  let := A.grScalar i a
  let := B.grScalar i b
  refine (h.cut i.succ).localized_fil_of_smul (M := M) (i := i) _
    (fun m t => ∃ s : A.deg0, A.red0 s = a m ∧ (A.toCut i.succ).f0 s = t)
    ?_ ?_ n ?_ ?_
  · intro m
    obtain ⟨s, mem, e⟩ : a m ∈ S.map A.red0 := by rw [hs]; exact ⟨_, m.property, rfl⟩
    exact ⟨⟨_, s, mem, rfl⟩, s, e, rfl⟩
  · rintro ⟨_, s, mem, rfl⟩
    obtain ⟨m, hm, e⟩ : A.red0 s ∈ M.map a := by rw [← hs]; exact ⟨_, mem, rfl⟩
    exact ⟨⟨m, hm⟩, s, e.symm, rfl⟩
  · rintro m t ⟨s, e, k⟩ x
    rw [← k]
    exact A.grVal_smul e x
  · rintro m t ⟨s, e, k⟩ y
    rw [← k, f.cutMap_f0]
    exact B.grVal_smul (show B.red0 (f.f0 s) = b m by rw [← res_red_ring, e, w]) y

end Hom.IsLocTray
end Tray
end OAI.NumberTheory.Transcendence
