module

public import OAI.NumberTheory.Langlands.SmRep.Basic

/-!
# Short exact sequences
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {π σ τ ν : SmRep G}

namespace Hom

lemma ext_iff_zero (f : π.Hom σ) : f = 0 ↔ ∀ x, f x = 0 :=
  ⟨by rintro rfl; exact fun _ => rfl, fun h => Hom.ext h⟩

lemma ne_zero_iff (f : π.Hom σ) : f ≠ 0 ↔ ∃ x, f x ≠ 0 := by
  rw [Ne, ext_iff_zero, not_forall]

lemma nontrivial_dom {f : π.Hom σ} (h : f ≠ 0) : Nontrivial π := by
  obtain ⟨x,hx⟩ := f.ne_zero_iff.mp h
  exact ⟨x,0, fun e => hx (by rw [e,map_zero])⟩

lemma nontrivial_cod {f : π.Hom σ} (h : f ≠ 0) : Nontrivial σ := by
  obtain ⟨x,hx⟩ := f.ne_zero_iff.mp h
  exact ⟨_,0,hx⟩

lemma ne_zero_of_injective {f : π.Hom σ} (h : Function.Injective f) (hn : Nontrivial π) :
    f ≠ 0 := by
  rintro rfl
  obtain ⟨_,_,hne⟩ := hn
  exact hne (h rfl)

lemma ne_zero_of_surjective {f : π.Hom σ} (h : Function.Surjective f) (hn : Nontrivial σ) :
    f ≠ 0 := by
  rintro rfl
  obtain ⟨x,hx⟩ := exists_ne (0 : σ)
  obtain ⟨_,rfl⟩ := h x
  exact hx rfl

def lift (i : π.Hom σ) (hi : Function.Injective i)
    (f : ν.Hom σ) (hf : ∀ x, f x ∈ i.range) : ν.Hom π :=
  (i.isoRange hi).symm.toHom.comp (f.codRestrict i.range hf)

@[simp]
lemma lift_apply (i : π.Hom σ) (hi) (f : ν.Hom σ) (hf) (x : ν) :
    i (i.lift hi f hf x) = f x :=
  congrArg i.range.incl ((i.isoRange hi).apply_symm_apply (f.codRestrict i.range hf x))

def desc (p : σ.Hom τ) (hp : Function.Surjective p)
    (f : σ.Hom ν) (hf : p.ker ≤ f.ker) : τ.Hom ν :=
  (f.liftQ _ hf).comp (p.isoQuot hp).symm.toHom

@[simp]
lemma desc_apply (p : σ.Hom τ) (hp) (f : σ.Hom ν) (hf) (x : σ) :
    p.desc hp f hf (p x) = f x := by
  rw [← p.isoQuot_proj hp x]
  simp [desc, -isoQuot_proj]

lemma ses_ker_range (f : π.Hom σ) : SES f.ker.incl f.rangeRestrict where
  injective := f.ker.ses.injective
  exact x := by
    rw [← f.ker.mem_iff, f.mem_ker,
      ← f.range.ses.injective.eq_iff, incl_rangeRestrict, map_zero]
  surjective := f.rangeRestrict_surjective

end Hom

namespace SES

variable {i : π.Hom σ} {p : σ.Hom τ} (h : SES i p)

include h

lemma comp_eq_zero : p.comp i = 0 := Hom.ext h.comp_apply

def lift (f : ν.Hom σ) (hf : ∀ x, p (f x) = 0) : ν.Hom π :=
  i.lift h.injective f (fun x => (h.exact _).mp (hf x))

@[simp] lemma lift_apply (f : ν.Hom σ) (hf) (x : ν) :
    i (h.lift f hf x) = f x := i.lift_apply ..

def desc (f : σ.Hom ν) (hf : ∀ x, f (i x) = 0) : τ.Hom ν :=
  p.desc h.surjective f (by rw [← h.range_eq_ker, Hom.range_le]; exact hf)

@[simp] lemma desc_apply (f : σ.Hom ν) (hf) (x : σ) :
    h.desc f hf (p x) = f x := p.desc_apply ..

lemma iso_left (e : π.Iso ν) : SES (i.comp e.symm.toHom) p where
  injective := h.injective.comp e.symm.injective
  exact y := by
    rw [h.exact]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨e x,by simp⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,rfl⟩
  surjective := h.surjective

lemma iso_middle (e : σ.Iso ν) : SES (e.toHom.comp i) (p.comp e.symm.toHom) where
  injective := e.injective.comp h.injective
  exact y := by
    obtain ⟨y,rfl⟩ := e.surjective y
    simp [e.injective.eq_iff, h.exact]
  surjective := h.surjective.comp e.symm.surjective

lemma iso_right (e : τ.Iso ν) : SES i (e.toHom.comp p) where
  injective := h.injective
  exact y := by
    change e (p y) = 0 ↔ _
    rw [← map_zero e, e.injective.eq_iff, h.exact]
  surjective := e.surjective.comp h.surjective

lemma subsingleton_iff_injective : Subsingleton π ↔ Function.Injective p := by
  rw [← p.ker_eq_bot, ← h.range_eq_ker, i.range_eq_bot]
  constructor
  · intro hs
    rw [Hom.ext_iff_zero]
    intro x; rw [hs.elim x 0, map_zero]
  · rintro rfl
    exact ⟨fun _ _ => h.injective rfl⟩

lemma subsingleton_iff_surjective : Subsingleton τ ↔ Function.Surjective i := by
  rw [← i.range_eq_top, h.range_eq_ker, p.ker_eq_top]
  constructor
  · intro hs; exact Hom.ext fun _ => hs.elim _ _
  · rintro rfl
    constructor
    intro x y
    obtain ⟨_,rfl⟩ := h.surjective x
    obtain ⟨_,rfl⟩ := h.surjective y
    rfl

lemma isIso_left (hz : Subsingleton τ) : π.IsIso σ :=
  (i.ofBijective ⟨h.injective, h.subsingleton_iff_surjective.mp hz⟩).isIso

lemma isIso_right (hz : Subsingleton π) : σ.IsIso τ :=
  (p.ofBijective ⟨h.subsingleton_iff_injective.mp hz, h.surjective⟩).isIso

lemma subsingleton_iff : Subsingleton σ ↔ Subsingleton π ∧ Subsingleton τ := by
  constructor
  · intro hs; exact ⟨h.injective.subsingleton, h.surjective.subsingleton⟩
  · rintro ⟨hl,hr⟩
    exact (h.subsingleton_iff_injective.mp hl).subsingleton

lemma unique_left {j : ν.Hom σ} (h' : SES j p) : π.IsIso ν := by
  have hi := (i.isoRange h.injective).isIso
  rw [h.range_eq_ker, ← h'.range_eq_ker] at hi
  exact hi.trans (j.isoRange h'.injective).isIso.symm

lemma unique_right {q : σ.Hom ν} (h' : SES i q) : τ.IsIso ν := by
  have hp := (p.isoQuot h.surjective).isIso
  rw [← h.range_eq_ker, h'.range_eq_ker] at hp
  exact hp.symm.trans (q.isoQuot h'.surjective).isIso

lemma eq_zero_of_p {y : σ} (hy : p y = 0) (hi : ∀ x, i x = y → x = 0) : y = 0 := by
  obtain ⟨x,rfl⟩ := (h.exact _).mp hy
  rw [hi x rfl, map_zero]

end SES

namespace IsIso

lemma nontrivial_iff (e : π.IsIso σ) : Nontrivial π ↔ Nontrivial σ := by
  obtain ⟨e⟩ := e
  exact ⟨fun _ => e.injective.nontrivial, fun _ => e.symm.injective.nontrivial⟩

lemma subsingleton_iff (e : π.IsIso σ) : Subsingleton π ↔ Subsingleton σ := by
  rw [← not_nontrivial_iff_subsingleton, ← not_nontrivial_iff_subsingleton, e.nontrivial_iff]

lemma of_subsingleton (hp : Subsingleton π) (hs : Subsingleton σ) : π.IsIso σ :=
  ((0 : π.Hom σ).ofBijective ⟨fun _ _ _ => hp.elim _ _, fun _ => ⟨0,hs.elim _ _⟩⟩).isIso

end IsIso

namespace Sub

variable (S : π.Sub)

lemma subsingleton_sub_iff : Subsingleton (π.sub S) ↔ S = ⊥ := by
  rw [S.ses.subsingleton_iff_injective, ← Hom.ker_eq_bot]
  have he : S.proj.ker = S := Sub.ext S.proj_eq_zero
  rw [he]

lemma subsingleton_quot_iff : Subsingleton (π.quot S) ↔ S = ⊤ := by
  rw [S.ses.subsingleton_iff_surjective, ← Hom.range_eq_top, S.ses.range_eq_ker]
  have he : S.proj.ker = S := Sub.ext S.proj_eq_zero
  rw [he]

lemma nontrivial_sub_iff : Nontrivial (π.sub S) ↔ S ≠ ⊥ := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_sub_iff]

lemma nontrivial_quot_iff : Nontrivial (π.quot S) ↔ S ≠ ⊤ := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_quot_iff]

@[simp] lemma ker_proj : S.proj.ker = S := Sub.ext S.proj_eq_zero
@[simp] lemma range_incl : S.incl.range = S := S.ses.range_eq_ker.trans S.ker_proj

end Sub

end OAI.NumberTheory.Langlands.SmRep
