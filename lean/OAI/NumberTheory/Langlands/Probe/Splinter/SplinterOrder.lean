module

public import OAI.NumberTheory.Langlands.Probe.Splinter
import OAI.NumberTheory.Langlands.PriceSector

/-!
# Order and degree of approximate cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Splinter

open CategoryTheory Limits TriCat

variable {C : TriCat.{0}} {X : C} {P : Price C} {s t : Splinter X} {a b c d : ℝ}

lemma le_iff : s ≤ t ↔ s.i ≫ t.q = 0 := by
  constructor
  · rintro ⟨f, hf⟩
    rw [← hf, Category.assoc, t.tri.comp, comp_zero]
  · exact fun e => t.tri.lift e

lemma le_iff_q : s ≤ t ↔ ∃ f : s.B ⟶ t.B, s.q ≫ f = t.q := by
  rw [le_iff]
  refine ⟨s.tri.desc, ?_⟩
  rintro ⟨f, hf⟩
  rw [← hf, ← Category.assoc, s.tri.comp, zero_comp]

lemma le_of_phase (h : P.High a s.A) (l : P.Low a t.B) : s ≤ t :=
  le_iff.mpr (P.orth h l _)

lemma Band.mono (hs : s.Band P a b) (ha : c ≤ a) (hb : b ≤ d) : s.Band P c d :=
  ⟨P.high_mono hs.1 ha, P.low_mono hs.2 hb⟩

lemma has_cut (P : Price C) (X : C) (a : ℝ) : ∃ s : Splinter X, s.Band P a a := by
  obtain ⟨A, B, h, l, i, q, tri⟩ := P.exists_cut a X
  exact ⟨⟨A, B, i, q, tri⟩, h, l⟩

def cut (P : Price C) (X : C) (a : ℝ) : Splinter X := (has_cut P X a).choose

lemma cut_band (P : Price C) (X : C) (a : ℝ) : (cut P X a).Band P a a :=
  (has_cut P X a).choose_spec

lemma Band.cone (hs : s.Band P a b) (ht : t.Band P a b)
    {K : C} {f : s.A ⟶ t.A} (hf : f ≫ t.i = s.i)
    {g : t.A ⟶ K} (hg : C.tri f g) : P.Ioc a b K := by
  have e := hg.oct_ext t.tri (by rw [hf]; exact s.tri)
  exact ⟨P.high_right hg.ext ht.1 hs.1 (by linarith),
    P.low_left e hs.2 ht.2 (by linarith)⟩

lemma Band.deg_le (hs : s.Band P a b) (ht : t.Band P a b)
    (w : b ≤ a+1) (le : s ≤ t) : s.deg P a ≤ t.deg P a := by
  obtain ⟨f, hf⟩ := le
  obtain ⟨K, g, hg⟩ := C.cone f
  unfold deg
  rw [P.add hg.ext, turnIm_add]
  exact le_add_of_nonneg_right (P.turnIm_nonneg ((hs.cone ht hf hg).mono le_rfl w))

lemma Band.iso (hs : s.Band P a b) (ht : t.Band P a b)
    (w : b < a+1) (e : t.deg P a ≤ s.deg P a)
    {f : s.A ⟶ t.A} (hf : f ≫ t.i = s.i) : IsIso f := by
  obtain ⟨K, g, hg⟩ := C.cone f
  apply hg.iso₁
  by_contra nz
  unfold deg at e
  rw [P.add hg.ext, turnIm_add] at e
  exact e.not_gt (lt_add_of_pos_right _ (P.turnIm_pos w (hs.cone ht hf hg) nz))

lemma Band.deg_bound (hs : s.Band P a b) (ab : a ≤ b) (w : b ≤ a+1) :
    s.deg P a ≤ (cut P X a).deg P a :=
  hs.deg_le ((cut_band P X a).mono le_rfl ab) w (le_of_phase hs.1 (cut_band P X a).2)

end OAI.NumberTheory.Langlands.Probe.Splinter
