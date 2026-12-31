module

public import OAI.NumberTheory.Langlands.Probe.Inclusion
public import OAI.NumberTheory.Langlands.PriceDefs
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Retract closure

The image of a fully faithful exact functor from a category carrying bounded
cuts is closed under retracts. Suppose `F Y ⟶ X` admits a section; then
so does a presentation where the fiber has higher and higher phases, by
iteratively covering that fiber too and taking cones. Eventually the
retract itself is the image of a cut piece.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

universe u

open CategoryTheory Limits TriCat

variable {C : TriCat.{0}} {D : TriCat.{u}} {F : C ⥤ D}

namespace Inclusion

private lemma cover_high (h : Inclusion F) (P : Cuts C)
    {X : D} {Y : C} (i : X ⟶ F.obj Y) (p : F.obj Y ⟶ X) (e : i ≫ p = 𝟙 X)
    {a : ℝ} (ha : P.High a Y) (n : ℕ) :
    ∃ (U V : C) (W : D) (g : W ⟶ F.obj V) (q : F.obj V ⟶ X)
      (r : W ⟶ F.obj U) (s : F.obj U ⟶ W) (t : X ⟶ F.obj V),
      P.High (a + n) U ∧ D.tri g q ∧ r ≫ s = 𝟙 W ∧ t ≫ q = 𝟙 X := by
  induction n with
  | zero =>
    obtain ⟨W, g, k⟩ := D.fiber p
    obtain ⟨s, hs⟩ := k.splits_iff.mpr ⟨_, e⟩
    exact ⟨Y, Y, W, g, p, g, s, i, by simpa, k, hs, e⟩
  | succ n ih =>
    obtain ⟨U, V, W, g, q, r, s, t, hu, k, hs, ht⟩ := ih
    obtain ⟨U', hu'⟩ := C.exists_susp U
    obtain ⟨W', w, hw⟩ := D.cone s
    obtain ⟨r', hr'⟩ := hw.rot (hu'.map h.exact)
    obtain ⟨s', hs'⟩ := hr'.zero_iff.1.mp (hw.zero_iff.2.mpr ⟨_, hs⟩)
    obtain ⟨c, hc⟩ := h.bij.2 (s ≫ g)
    obtain ⟨V', f, hf⟩ := C.cone c
    obtain ⟨g', q', k', _, hq'⟩ := hw.oct k (by rw [← hc]; exact h.exact hf)
    refine ⟨U', V', W', g', q', r', s', t ≫ F.map f, ?_, k', hs', ?_⟩
    · simpa [← add_assoc] using (P.high_susp hu').mpr hu
    · rw [Category.assoc, hq', ht]

private lemma van (h : Inclusion F) (P : Cuts C)
    {U V : C} {a : ℝ} (hu : P.High a U) (hv : P.Low a V)
    (f : F.obj U ⟶ F.obj V) : f = 0 := by
  obtain ⟨g, rfl⟩ := h.bij.2 f
  rw [P.orth hu hv g, h.exact.map_zero]

theorem retract (h : Inclusion F) (P : Cuts C)
    {X : D} {Y : C} (i : X ⟶ F.obj Y) (p : F.obj Y ⟶ X) (e : i ≫ p = 𝟙 X) :
    InIm F X := by
  obtain ⟨a, b, ha, hb⟩ := P.bounded Y
  obtain ⟨n, hn⟩ := exists_nat_gt (b-a)
  obtain ⟨U, V, W, g, q, r, s, t, hu, k, hs, ht⟩ := h.cover_high P i p e ha n
  have hu' : P.High b U := P.high_mono hu (by linarith)
  obtain ⟨A, B, hA, hB, _, _, l⟩ := P.exists_cut b V
  obtain ⟨f, j, hl⟩ := (h.exact l).ext
  obtain ⟨x, hx⟩ := k.desc (k := j) (by
    rw [← Category.id_comp (g ≫ j), ← hs, Category.assoc,
      h.van P hu' hB (s ≫ g ≫ j), comp_zero])
  obtain ⟨y, hy⟩ := hl.desc (k := q) (by
    rw [← Category.comp_id (f ≫ q), ← e, ← Category.assoc,
      h.van P hA hb ((f ≫ q) ≫ i), zero_comp])
  refine ⟨B, ⟨⟨y, x, ?_, ?_⟩⟩⟩
  · obtain ⟨A', m⟩ := C.exists_susp A
    obtain ⟨_, z⟩ := hl.rot (m.map h.exact)
    have hA' : P.High b A' := P.high_mono ((P.high_susp m).mpr hA) (by linarith)
    exact z.desc_ext (h.van P hA' hB) (by rw [← Category.assoc, hy, hx, Category.comp_id])
  · rw [← Category.id_comp (x ≫ y), ← ht, Category.assoc,
      ← Category.assoc q, hx, hy]

end Inclusion

end OAI.NumberTheory.Langlands.Probe
