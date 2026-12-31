module

public import OAI.NumberTheory.Langlands.LatticeModifications.Legend
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width

/-!
# Compact sets of widths

For fixed bounded amplitudes, across every limiting climate in a
belt the tints range over a common compact set. With amplitudes
bounded below slotwise it consists of bold tints, with strictly
positive nominal volume.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply Filter
open scoped Topology

namespace Supply.Face

def paletteBox (f : Face) (Z : Finset ℕ) (δ R : ℝ) : Set (f → ℝ) :=
  Set.Icc 0 (fun _ => R) ∩ {x | ∀ j ∈ Z, δ ≤ ∑ i, f.focus j x i}

variable {f : Face} {Z : Finset ℕ} {x : f → ℝ} {δ R : ℝ}

lemma compact_paletteBox : IsCompact (f.paletteBox Z δ R) := by
  refine isCompact_Icc.inter_right ?_
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_finsetSum _ (fun i _ => ?_))
  exact (continuous_apply i).comp (f.focus j).continuous_of_finiteDimensional

lemma saturated (hd : 0 < δ) (hx : x ∈ f.paletteBox Z δ R) (j : ℕ) (hj : j ∈ Z) :
    0 < f.focus j x := by
  refine lt_of_le_of_ne ?_ ?_
  · intro i
    rw [focus_apply]
    split
    · exact hx.1.1 i
    · exact le_rfl
  · intro e
    have := hd.trans_le (hx.2 j hj)
    simp [← e] at this

end Supply.Face

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace Terrain

def samples (D : Set (Terrain l y)) (Z : Finset ℕ) (f : Face) (δ R : ℝ) :
    Set (S.Tints Z) :=
  {u | ∃ t ∈ D, ∃ x ∈ f.paletteBox Z δ R, t.wash Z f x = u}

def swatch (D : Set (Terrain l y)) (Z : Finset ℕ) (f : Face) (δ R : ℝ) :
    Set (S.Tints Z) :=
  closure (samples D Z f δ R)

variable {D : Set (Terrain l y)} {Z : Finset ℕ} {f : Face} {δ R : ℝ}

lemma Climate.swatch {I : Type} {U : UFrame I} {T : I → Terrain l y} {t}
    (m : Climate U f T t) (h : ∀ᶠ i in U.f, T i ∈ D)
    {x} (hx : x ∈ f.paletteBox Z δ R) :
    t.wash Z f x ∈ swatch D Z f δ R :=
  mem_closure_of_tendsto (m.wash tendsto_const_nhds Z) (h.mono fun _ hi => ⟨_, hi, x, hx, rfl⟩)

lemma Belt.ultra_samples (b : Belt f D) (U : Ultrafilter (S.Tints Z))
    (h : samples D Z f δ R ∈ U) :
    ∃ t, Legal f (l := l) (y := y) t ∧ ∃ x ∈ f.paletteBox Z δ R,
      U.toFilter ≤ 𝓝 (t.wash Z f x) := by
  change ∀ᶠ u in U.toFilter, u ∈ samples D Z f δ R at h
  obtain ⟨_, t₀, -⟩ := h.exists
  let : Nonempty (Terrain l y) := ⟨t₀⟩
  choose! T ht X hx e using
    (fun u (h : u ∈ samples D Z f δ R) => (show ∃ t ∈ D, ∃ x ∈ _, _ from h))
  obtain ⟨t,m⟩ := b.limit (U := ⟨U⟩) (h.mono ht)
  obtain ⟨x,xp,xt⟩ := Face.compact_paletteBox.ultrafilter_le_nhds
    (U.map X) (le_principal_iff.mpr (h.mono hx))
  refine ⟨t, m.toLegal, x, xp, tendsto_id'.mp ?_⟩
  exact (m.wash (X := X) xt Z).congr' (h.mono e)

lemma Belt.compact_swatch (b : Belt f D) :
    IsCompact (swatch D Z f δ R) := by
  refine (TotallyBounded.closure ?_).isCompact_of_isClosed isClosed_closure
  refine totallyBounded_iff_ultrafilter.mpr fun U hu => ?_
  obtain ⟨_, -, _, -, e⟩ := b.ultra_samples U (le_principal_iff.mp hu)
  exact cauchy_nhds.mono e

lemma Belt.mem_swatch (b : Belt f D) {u} (h : u ∈ swatch D Z f δ R) :
    ∃ t, Legal f (l := l) (y := y) t ∧
      ∃ x ∈ f.paletteBox Z δ R, t.wash Z f x = u := by
  obtain ⟨U,s,e⟩ := mem_closure_iff_ultrafilter.mp h
  obtain ⟨t,m,x,xp,a⟩ := b.ultra_samples U s
  exact ⟨t,m,x,xp,tendsto_nhds_unique (tendsto_id'.mpr a) (tendsto_id'.mpr e)⟩

lemma Belt.bold_swatch (b : Belt f D) {u} (h : u ∈ swatch D Z f δ R) (hd : 0 < δ) :
    S.Bold p y u := by
  obtain ⟨t,m,x,xp,rfl⟩ := b.mem_swatch h
  exact m.bold (Face.saturated hd xp)

end Terrain

lemma ClockData.Bold.span_pos {Leg : Type} {c : ClockData Leg} {p ord x}
    (hx : c.Bold p ord x) (i) :
    0 < c.span (c.bleed x) i := by
  induction hx with
  | ink h _ => rw [bleed_ink]; exact h.basic.span_pos i
  | add _ _ g h => rw [map_add, map_add]; exact add_pos g h
  | smul _ hp h => rw [map_smul, map_smul]; exact mul_pos hp h

namespace FieldSetup

variable (S) {Z : Finset ℕ}

def vibrance (u : S.Tints Z) : ℝ :=
  ∏ j, S.clock.lenRR 0 (S.clock.bleed (u j))

lemma continuous_vibrance : Continuous (S.vibrance (Z := Z)) :=
  continuous_finsetProd _ fun _ _ =>
    S.clock.continuous_lenRR continuous_const
      (S.clock.bleed.continuous_of_finiteDimensional.comp (continuous_apply _))

lemma vibrance_smul (r : ℝ) (u : S.Tints Z) :
    S.vibrance (r • u) = r ^ (S.clock.totalDim * Z.card) * S.vibrance u := by
  simp [vibrance, ClockData.lenRR_smul, Finset.prod_mul_distrib, pow_mul]

variable {S}

lemma Bold.vibrance {u : S.Tints Z} (hu : S.Bold p y u) :
    0 < S.vibrance u :=
  Finset.prod_pos (fun _ _ => S.clock.lenRR_pos _ (hu _).span_pos)

end FieldSetup

end OAI.NumberTheory.Langlands.LatticeModifications
