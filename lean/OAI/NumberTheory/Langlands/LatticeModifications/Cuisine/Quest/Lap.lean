module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Woof
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Woof.Relay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Place exact lifted slots; sample arithmetic.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open PIT Supply Stereo Filter
open scoped Topology

variable {J : Type} {s : Station J} {M : Machine J}
    {x : Qty} {A : J → Tokens} {m : J → Marker}

lemma sticker_open {a : Sticker J} (lit : a.Lit s) : s.Open a.bag := by
  refine ⟨lit.roleSpare, ?_⟩
  filter_upwards [lit.strip, lit.forMark, lit.marked] with i step he h
  have reg := step.regular.union he.regular
  rwa [Finset.sdiff_union_of_subset h.1.subset] at reg

def Mass (s : Station J) (m : J → Marker) (E : Battery M) (i : J) :=
  (M.bench i).rank (E i) * s.unit m i

lemma sticker_swell (lit : Sticker.Lit ⟨A,m,x⟩ s)
    (exactWidth : ∀ᶠ i in s.U.f, (A i).width = x)
    {E : Battery M} {c : ℝ}
    (t : Tendsto (Mass s m E) s.U.f (𝓝 c)) :
    Swell M s x (.word A E) (fun _ => x) m c := by
  have tm : Tendsto (fun i => weight M (.word A E) i * s.unit m i) s.U.f (𝓝 c) := by
    simp only [weight_word]; exact t
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ⟨_, tm.eventually (ge_mem_nhds (lt_add_one _))⟩⟩,
    lit.white, tm⟩
  · exact ⟨lit.width.supports, Eventually.of_forall fun _ => lit.width.supports,
      Eventually.of_forall fun _ => le_rfl, tendsto_const_nhds⟩
  · simp only [Batch.use_word]
    exact lit.allowed
  · filter_upwards [exactWidth] with i hi j
    dsimp only
    rw [Batch.word_term]
    exact ⟨rfl, hi⟩
  · simp only [Batch.use_word]
    exact sticker_open lit
  · filter_upwards [lit.marked, lit.forMark, lit.gate] with i h h' h''
    simp only [Batch.word_term]
    exact ⟨fun _ => h.1, h', h''⟩

variable {I : Type} {U : UFrame I} {B : I → Type} {w : Woof J U B}

lemma sticker_row (hw : w.Holds s.U) (pad : 0 ≤ s.pad)
    (lit : Sticker.Lit ⟨A,m,x⟩ s)
    (fee : ∀ᶠ i in s.U.f, (A i).width = x) :
    ∀ᶠ i in U.f, Sticker.Lit ⟨w.read A i, w.read m i, x⟩ (w.station s i) := by
  filter_upwards [
    hw.fixed pad lit.toOrdMark ⟨sticker_open lit,fee⟩,
    hw.iff.mp lit.forMark,
    hw.iff.mp lit.strip] with i h forMark strip
  exact ⟨h.1, forMark, strip, h.2.1.spare⟩

open Metric in
lemma temper_rows {flat : UFrame J} (hw : w.Holds flat)
    {f : J → ℝ} {c} (t : Tendsto f flat.f (𝓝 c)) :
    ∃ d : I → ℝ, Tendsto d U.f (𝓝 c) ∧
      ∀ᶠ i in U.f, Tendsto (w.read f i) (w.inner i).f (𝓝 (d i)) := by
  have ball {ε} (hε : 0 < ε) :
      ∀ᶠ i in U.f, ∀ᶠ b in (w.inner i).f, w.read f i b ∈ closedBall c ε :=
    hw.iff.mp (t.eventually (closedBall_mem_nhds c hε))
  have h : ∀ᶠ i in U.f, ∃ e, Tendsto (w.read f i) (w.inner i).f (𝓝 e) := by
    filter_upwards [ball zero_lt_one] with i hi
    obtain ⟨e,_,he⟩ := (isCompact_closedBall c 1).ultrafilter_le_nhds'
      ((w.inner i).ultra.map (w.read f i)) hi
    exact ⟨e, he⟩
  obtain ⟨d,hd⟩ := h.choice
  refine ⟨d, Metric.tendsto_nhds.mpr (fun ε hε => ?_), hd⟩
  filter_upwards [hd, ball (half_pos hε)] with i h g
  exact lt_of_le_of_lt (isClosed_closedBall.mem_of_tendsto h g) (half_lt_self hε)

lemma sticker_union (hs : s.Adjusted)
    {Y : J → Tokens} {z : Qty}
    (lit : Sticker.Lit ⟨A,m,x⟩ s)
    (white : s.F.White z)
    (fee : ∀ᶠ i in s.U.f, (A i ∪ Y i : Tokens).width = z)
    (step : ∀ᶠ i in s.U.f, (Y i).Steps)
    (before : ∀ᶠ i in s.U.f, (s.K i).Before (Y i) (m i).word)
    (allow : Allowed s.U s.K s.F Y)
    (spare : RoleSpare s.U Y) :
    Sticker.Lit ⟨(fun i => A i ∪ Y i), m, z⟩ s := by
  have sp := lit.roleSpare.union spare
  refine ⟨⟨⟨white, ?_, lit.allowed.union allow, ?_, lit.gate, hs.trim _ sp⟩,
    ?_⟩, lit.forMark, ?_, sp⟩
  · change Near s (fun i => (A i ∪ Y i : Tokens).width) z
    refine ⟨white.supports, ?_, ?_, fun c ε hε => ?_⟩
    · filter_upwards [fee] with i hi; rw [hi]; exact white.supports
    · filter_upwards [fee] with i hi; rw [hi]
    · filter_upwards [fee] with i hi
      rw [hi]
      exact (le_add_of_nonneg_right hs.pad).trans (le_add_of_nonneg_right hε.le)
  · filter_upwards [lit.marked, before] with i p b
    exact ⟨p.1.union b, p.2⟩
  · filter_upwards [lit.plain, step] with i p q
    exact p.union q.plain
  · filter_upwards [lit.strip, step] with i p q t ht
    obtain ⟨h,ne⟩ := Finset.mem_sdiff.mp ht
    rcases Finset.mem_union.mp h with a|b
    · exact p t (Finset.mem_sdiff.mpr ⟨a,ne⟩)
    · exact q t b

open scoped Ac

theorem mass_exists (M : Machine J) (s : Station J) (m : J → Marker)
    {c : ℝ} (h : 0 ≤ c) : ∃ E : Battery M, Tendsto (Mass s m E) s.U.f (𝓝 c) := by
  have hp i : 0 < s.unit m i := Scale.unit_pos ..
  choose E hE using fun i => (M.bench i).has_rank _ (div_nonneg h (hp i).le)
  refine ⟨E, ?_⟩
  have : Mass s m E = fun _ => c := by
    funext i
    rw [Mass, hE, div_mul_cancel₀ _ (hp i).ne']
  rw [this]
  exact tendsto_const_nhds

lemma mass_tensor {E P : Battery M} {c : ℝ}
    (t : Tendsto (Mass s m E) s.U.f (𝓝 c)) (r : RankOne M s.U P) :
    Tendsto (Mass s m (fun i => E i ⊗ₒ P i)) s.U.f (𝓝 c) := by
  apply t.congr'
  filter_upwards [r] with i h
  rw [Mass, Mass, Bench.rank_tensor, h, mul_one]

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
