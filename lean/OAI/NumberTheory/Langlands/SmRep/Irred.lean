module

public import OAI.NumberTheory.Langlands.SmRep.Basic

/-!
# Irreducibility
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {π σ : SmRep G}

lemma nontrivial_sub_iff (π : SmRep G) : Nontrivial π.Sub ↔ Nontrivial π := by
  constructor
  · intro h
    obtain ⟨x, -, hx⟩ := (Sub.ne_bot_iff (π := π) ⊤).mp top_ne_bot
    exact ⟨x,0,hx⟩
  · intro h
    obtain ⟨x,hx⟩ := exists_ne (0 : π)
    exact ⟨⊤,⊥,(Sub.ne_bot_iff ⊤).mpr ⟨x,Sub.mem_top _,hx⟩⟩

lemma irred_iff (π : SmRep G) :
    π.Irred ↔ Nontrivial π ∧ ∀ S : π.Sub, S = ⊥ ∨ S = ⊤ := by
  rw [Irred, isSimpleOrder_iff, nontrivial_sub_iff]

lemma Iso.irred_iff (e : π.Iso σ) : π.Irred ↔ σ.Irred := e.subEquiv.isSimpleOrder_iff

lemma IsIso.irred_iff (h : π.IsIso σ) : π.Irred ↔ σ.Irred := h.some.irred_iff

namespace Irred

variable (h : π.Irred)
include h

lemma nontrivial : Nontrivial π := ((π.irred_iff).mp h).1

lemma eq_bot_or_eq_top (S : π.Sub) : S = ⊥ ∨ S = ⊤ := ((π.irred_iff).mp h).2 S

lemma eq_top {S : π.Sub} {x : π} (hx : x ∈ S) (hx' : x ≠ 0) : S = ⊤ :=
  (h.eq_bot_or_eq_top S).resolve_left ((S.ne_bot_iff).mpr ⟨x,hx,hx'⟩)

lemma span {x : π} (hx : x ≠ 0) : π.span {x} = ⊤ :=
  h.eq_top (π.mem_span_singleton _) hx

lemma injective {f : π.Hom σ} (hf : f ≠ 0) : Function.Injective f :=
  f.ker_eq_bot.mp ((h.eq_bot_or_eq_top _).resolve_right fun h => hf (f.ker_eq_top.mp h))

lemma surjective {f : σ.Hom π} (hf : f ≠ 0) : Function.Surjective f :=
  f.range_eq_top.mp ((h.eq_bot_or_eq_top _).resolve_left fun h => hf (f.range_eq_bot.mp h))

lemma bijective (hσ : σ.Irred) {f : π.Hom σ} (hf : f ≠ 0) : Function.Bijective f :=
  ⟨h.injective hf, hσ.surjective hf⟩

lemma of_surjective (f : π.Hom σ) (hf : Function.Surjective f) (hn : Nontrivial σ) :
    σ.Irred := by
  have hz : f ≠ 0 := by
    obtain ⟨y, hy⟩ := exists_ne (0 : σ)
    obtain ⟨x, rfl⟩ := hf y
    rintro rfl
    exact hy rfl
  exact (f.ofBijective ⟨h.injective hz,hf⟩).irred_iff.mp h

lemma isIso (hσ : σ.Irred) {f : π.Hom σ} (hf : f ≠ 0) : π.IsIso σ :=
  (f.ofBijective (h.bijective hσ hf)).isIso

end Irred

lemma irred_of_span (h : Nontrivial π) (hs : ∀ x : π, x ≠ 0 → π.span {x} = ⊤) :
    π.Irred := by
  refine π.irred_iff.mpr ⟨h, fun S => or_iff_not_imp_left.mpr fun h => ?_⟩
  obtain ⟨x,hx,hx'⟩ := S.ne_bot_iff.mp h
  rw [← top_le_iff, ← hs x hx', span_le, Set.singleton_subset_iff]
  exact hx

lemma isIso_out (π : SmRep G) : π.IsIso π.isoClass.out :=
  isoClass_eq_iff.mp π.isoClass.isoClass_out.symm

def irr (π : SmRep G) (h : π.Irred) : Irr G :=
  ⟨π.isoClass, π.isIso_out.irred_iff.mp h⟩

@[simp] lemma irr_isoClass (π : SmRep G) (h) : (π.irr h).isoClass = π.isoClass := rfl

@[simp] lemma irr_eq_irr (hπ hσ) : π.irr hπ = σ.irr hσ ↔ π.IsIso σ := by
  rw [Irr.ext_iff, irr_isoClass, irr_isoClass, isoClass_eq_iff]

lemma irr_eq_iff (hπ) (x : Irr G) : π.irr hπ = x ↔ π.IsIso x.out := by
  rw [Irr.ext_iff, irr_isoClass, ← isoClass_eq_iff, Irr.isoClass_out]

@[simp] lemma Irr.irr_out (x : Irr G) : x.out.irr x.irred = x := Irr.ext x.isoClass_out

lemma Irr.out_isIso_iff (x y : Irr G) : x.out.IsIso y.out ↔ x = y := by
  rw [← irr_eq_irr x.irred y.irred, irr_out, irr_out]

lemma irred_of_isoLine (e : π ≃ₗ[ℂ] ℂ) : π.Irred := by
  apply irred_of_span e.symm.injective.nontrivial
  intro x hx
  apply (Sub.eq_top_iff _).mpr
  intro y
  have he : e x ≠ 0 := (map_ne_zero_iff _ e.injective).mpr hx
  have : (e y / e x) • x = y := e.injective (by simp [div_mul_cancel₀ _ he])
  exact this ▸ (π.span {x}).smul_mem _ (mem_span_singleton _ _)

variable (G) in
lemma irred_trivial : (trivial G ℂ).Irred :=
  irred_of_isoLine (LinearEquiv.refl ℂ ℂ)

instance : Inhabited (Irr G) := ⟨(trivial G ℂ).irr (irred_trivial G)⟩

open scoped Classical in
def Irr.ofRep (π : SmRep G) : Irr G := if h : π.Irred then π.irr h else default

lemma Irr.ofRep_eq_irr (π : SmRep G) (h : π.Irred) : Irr.ofRep π = π.irr h := dite_eq_left h

end OAI.NumberTheory.Langlands.SmRep
