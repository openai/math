module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Lower envelope in the limit procedure

Real pre-limit functions; no boundedness assumption here.
Part of the method of P4 Proposition force:limit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Set Filter Topology

variable {I : Type*}

/-- A system of comparisons between a fixed set X and varying sets `Y i`:
the relation becomes finer with increasing depth. -/
structure Drift (U : UFrame I) (X : Type*) (Y : I → Type*) where
  near (d : ℝ) (x : X) {i} (y : Y i) : Prop
  mono {c d : ℝ} (h : c ≤ d) {x i} {y : Y i} : near d x y → near c x y

namespace Drift

variable {U : UFrame I} {X : Type*} {Y : I → Type*}
  (D : Drift U X Y) (u : ∀ i, Y i → ℝ)

/-- A height is secure at x if eventually all sufficiently near values reach it. -/
def Secure (x : X) (b : ℝ) : Prop :=
  ∃ d, ∀ᶠ i in U.f, ∀ y : Y i, D.near d x y → b ≤ u i y

/-- Extended value at x. -/
def low (x : X) : EReal :=
  ⨆ (b : ℝ) (_ : D.Secure u x b), (b : EReal)

lemma lt_low_iff (x : X) (a : EReal) :
    a < D.low u x ↔ ∃ b : ℝ, D.Secure u x b ∧ a < b := by
  simp [low, lt_iSup_iff]

variable {D u} {x : X} {a : ℝ}

lemma Secure.le_low (h : D.Secure u x a) : a ≤ D.low u x :=
  le_iSup₂_of_le a h le_rfl

lemma Secure.deeper (h : D.Secure u x a) (c : ℝ) :
    ∃ d ≥ c, ∀ᶠ i in U.f, ∀ y : Y i, D.near d x y → a ≤ u i y := by
  obtain ⟨d,h⟩ := h
  exact ⟨max c d, le_max_left .., h.mono (fun _ hi _ he => hi _ (D.mono (le_max_right ..) he))⟩

lemma secure_of_lt (h : a < D.low u x) : D.Secure u x a := by
  obtain ⟨b, ⟨d,hb⟩, hab⟩ := (D.lt_low_iff ..).mp h
  exact ⟨d,hb.mono fun _ hi _ he => ((EReal.coe_lt_coe_iff.mp hab).le.trans (hi _ he))⟩

lemma witness (h : D.low u x < a) (d : ℝ) :
    ∀ᶠ i in U.f, ∃ y : Y i, D.near d x y ∧ u i y < a := by
  by_contra he
  have he' := Ultrafilter.eventually_not.mpr he
  push Not at he'
  exact h.not_ge (Secure.le_low ⟨d, he'⟩)


variable {T : Type*} [TopologicalSpace T]

/-- Arc values change little in precision. Formulated directly with the
quantifier uniform in the pre-limit fibers needed to cover a compact set. -/
def Stable (D : Drift U X Y) (f : T → X) : Prop :=
  ∀ (t : T) (d : ℝ), ∃ V ∈ 𝓝 t, ∃ c,
    ∀ᶠ i in U.f, ∀ s ∈ V, ∀ y : Y i, D.near c (f s) y → D.near d (f t) y

variable {f : T → X}

lemma Stable.low_lsc (hf : D.Stable f) (u : ∀ i, Y i → ℝ) :
    LowerSemicontinuous (fun t => D.low u (f t)) := by
  intro t b hb
  obtain ⟨a,⟨d,hd⟩,ha⟩ := (D.lt_low_iff ..).mp hb
  obtain ⟨V,hV,c,hc⟩ := hf t d
  filter_upwards [hV] with s hs
  refine ha.trans_le (Secure.le_low ⟨c,?_⟩)
  filter_upwards [hd,hc] with i hi he y hy
  exact hi y (he s hs y hy)


/-- Uniform security for a strict lower test on a compact set. -/
lemma Stable.low_compact (hf : D.Stable f) {K : Set T} (hk : IsCompact K)
    (b : T → ℝ) (hb : UpperSemicontinuousOn b K)
    (hlt : ∀ t ∈ K, b t < D.low u (f t)) :
    ∃ ε > 0, ∃ d, ∀ᶠ i in U.f, ∀ t ∈ K, ∀ y : Y i, D.near d (f t) y → b t + ε ≤ u i y := by
  refine hk.induction_on ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,0,.of_forall fun _ _ h => h.elim⟩
  · rintro _ _ h ⟨ε,hε,d,hd⟩
    exact ⟨ε,hε,d,hd.mono fun _ hi t ht => hi t (h ht)⟩
  · rintro _ _ ⟨ε,hε,d,hd⟩ ⟨δ,hδ,e,he⟩
    refine ⟨min ε δ, lt_min hε hδ, max d e, ?_⟩
    filter_upwards [hd,he] with i hi hj t ht y hy
    rcases ht with h|h
    · exact le_trans (by gcongr; exact min_le_left ..) (hi t h y (D.mono (le_max_left ..) hy))
    · exact le_trans (by gcongr; exact min_le_right ..) (hj t h y (D.mono (le_max_right ..) hy))
  · intro t ht
    obtain ⟨a,⟨d,hd⟩,ha⟩ := (D.lt_low_iff ..).mp (hlt t ht)
    obtain ⟨V,hV,c,hc⟩ := hf t d
    obtain ⟨m,htm,hma⟩ := exists_between (EReal.coe_lt_coe_iff.mp ha)
    refine ⟨V ∩ {s | b s < m}, inter_mem (mem_nhdsWithin_of_mem_nhds hV) (hb t ht m htm),
      a - m, sub_pos.mpr hma, c, ?_⟩
    filter_upwards [hd,hc] with i hi hj s hs y hy
    exact (show _ ≤ a from by simpa [← add_sub_assoc, add_comm, sub_le_iff_le_add]
      using (show b s < m from hs.2).le).trans (hi _ (hj _ hs.1 _ hy))

end Drift
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
