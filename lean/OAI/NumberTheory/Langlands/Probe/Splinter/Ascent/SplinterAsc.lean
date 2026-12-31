module

public import OAI.NumberTheory.Langlands.Probe.Splinter.SplinterOrder
import OAI.NumberTheory.Langlands.PriceSector

/-!
# Ascents: closure and control of maps to low targets

Take a compatible increasing family of cut-like triangles of small phase
error, bounded above by another such triangle, with convergent charges.
Then that upper bound is the least such, and maps from its upper part to
low objects are determined on the upper parts of the sequence.

We prove this by taking a "kernel": a greatest subpiece where such a map
is zero. Constructed simply by cutting the fiber. If the map vanishes on
the approximants, the kernel has the full degree and so is everything.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Splinter

open CategoryTheory Limits TriCat Filter Topology

variable {C : TriCat.{0}} {X : C} {P : Price C} {s : ℕ → Splinter X} {t : Splinter X}
  {a b c d : ℝ}

/-- An ascent to an upper bound whose charge is the limiting charge, all
in a common band. (We don't need monotonicity of the sequence here.) -/
structure Ascent (P : Price C) (a b : ℝ) (s : ℕ → Splinter X) (t : Splinter X) : Prop where
  seq (n : ℕ) : (s n).Band P a b
  band : t.Band P a b
  le (n : ℕ) : s n ≤ t
  lim : Tendsto (fun n => P.Z (s n).A) atTop (𝓝 (P.Z t.A))

namespace Ascent

lemma mono (h : Ascent P a b s t) (ha : c ≤ a) (hb : b ≤ d) :
    Ascent P c d s t :=
  ⟨fun n => (h.seq n).mono ha hb, h.band.mono ha hb, h.le, h.lim⟩

lemma lim_deg (h : Ascent P a b s t) (p : ℝ) :
    Tendsto (fun n => (s n).deg P p) atTop (𝓝 (t.deg P p)) :=
  ((turnImCLM p).continuous.tendsto _).comp h.lim

lemma vanish (h : Ascent P a b s t) (ab : a ≤ b) (w : b < a+1)
    {Y : C} (f : t.A ⟶ Y) (hy : P.Low b Y)
    (hf : ∀ n, ∃ g : (s n).A ⟶ t.A, g ≫ t.i = (s n).i ∧ g ≫ f = 0) : f = 0 := by
  obtain ⟨F, r, tr⟩ := C.fiber f
  obtain ⟨k, hk⟩ := has_cut P F a
  -- Promote k.i ≫ r ≫ t.i to a splinter
  let j : k.A ⟶ t.A := k.i ≫ r
  obtain ⟨Z, z, tj⟩ := C.cone j
  obtain ⟨B, q, tq⟩ := C.cone (j ≫ t.i)
  let v : Splinter X := ⟨k.A, B, j ≫ t.i, q, tq⟩
  have hz := P.low_ext (k.tri.oct_ext tr tj) (P.low_mono hk.2 ab) hy
  have hv : v.Band P a b :=
    ⟨hk.1, P.low_ext (tj.oct_ext t.tri tq) hz h.band.2⟩
  -- Every step maps to v
  have le (n : ℕ) : s n ≤ v := by
    obtain ⟨g, hg, hg'⟩ := hf n
    obtain ⟨g', e⟩ := tr.lift hg'
    obtain ⟨l, hl⟩ := k.tri.lift (k := g') (P.orth (h.seq n).1 hk.2 _)
    refine ⟨l, ?_⟩
    change l ≫ (k.i ≫ r) ≫ t.i = _
    rw [← Category.assoc, ← Category.assoc, hl, e, hg]
  have deg : t.deg P a ≤ v.deg P a :=
    le_of_tendsto' (h.lim_deg a) (fun n => (h.seq n).deg_le hv w.le (le n))
  have : IsIso j := hv.iso h.band w deg rfl
  rw [← cancel_epi j, comp_zero]
  unfold j
  rw [Category.assoc, tr.comp, comp_zero]

lemma least (h : Ascent P a b s t) (ab : a ≤ b) (w : b < a+1)
    {u : Splinter X} (hu : P.Low b u.B) (le : ∀ n, s n ≤ u) : t ≤ u := by
  rw [le_iff]
  apply h.vanish ab w _ hu
  intro n
  obtain ⟨g, hg⟩ := h.le n
  exact ⟨g, hg, by rw [← Category.assoc, hg]; exact le_iff.mp (le n)⟩

lemma iso (h : Ascent P a b s t) {u : Splinter X} (k : Ascent P a b s u)
    (ab : a ≤ b) (w : b < a+1) : ∃ e : t.A ≅ u.A, e.hom ≫ u.i = t.i := by
  obtain ⟨g, hg⟩ := h.least ab w k.band.2 k.le
  have := h.band.iso k.band w (tendsto_nhds_unique (k.lim_deg a) (h.lim_deg a)).le hg
  exact ⟨asIso g, hg⟩

lemma tail (h : Ascent P a b s t) : Ascent P a b (fun n => s (n+1)) t :=
  ⟨fun _ => h.seq _, h.band, fun _ => h.le _, h.lim.comp (tendsto_add_atTop_nat 1)⟩

end Ascent

end OAI.NumberTheory.Langlands.Probe.Splinter
