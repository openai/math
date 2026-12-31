module

public import OAI.NumberTheory.Langlands.BUP.Tempo
public import OAI.NumberTheory.Langlands.Price.Distance
import OAI.NumberTheory.Langlands.Price.Display
public import OAI.NumberTheory.Langlands.Price.PhaseDef
import OAI.NumberTheory.Langlands.Price.Regular.Phase
import OAI.NumberTheory.Langlands.Price.Comparison

/-!
# Phase estimates and continuity in bounded ultraproducts
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.DSeries.Stamp

open CategoryTheory Filter Topology

variable {I : Type*} {U : UFrame I} {C E : I → TriCat.{0}} {A B : TriCat.{0}}
  {P : ∀ i, Price (C i)} {Q : ∀ i, Price (E i)}
  {V : Price A} {W : Price B}
  {F : ∀ i, C i ⥤ E i} {p δ k : ℝ}
  {X : ∀ i, C i} {x : A} {y : B}

variable (v : (now U C P).Stamp V X x)
  (w : (now U E Q).Stamp W (fun i => (F i).obj (X i)) y)
  (e : ∀ᶠ i in U.f, TriCat.Exact (F i))
  (mass : ∀ᶠ i in U.f, ∀ Z, (Q i).mass ((F i).obj Z) ≤ k * (P i).mass Z)
include v w mass

lemma transport_mass : W.mass y ≤ k * V.mass x :=
  le_of_tendsto_of_tendsto w.tendsto_mass (v.tendsto_mass.const_mul k)
    (mass.mono fun _ t => t _)

include e

lemma transport_ge
    (t : ∀ᶠ i in U.f, ∀ ⦃p Z⦄, (P i).Ge p Z → (Q i).Ge (p-δ) ((F i).obj Z))
    (hg : V.Ge p x) : W.Ge (p-δ) y := by
  have hp := aligned_now v.bulk
  rw [W.ge_iff_r]
  intro r hr

  let a := r+1+δ
  have hn := hp.neg_lower tendsto_const_nhds ((now ..).ge_iff.mp (v.ge_iff.mpr hg) a (by unfold a; linarith))
  have ht := ((hp.lower _).mass_zero hn).const_mul k
  rw [mul_zero] at ht
  refine tendsto_nhds_unique (w.tendsto_r r) <|
    squeeze_zero' (Eventually.of_forall fun i => (Q i).r_nonneg _ _) ?_ ht
  filter_upwards [e, mass, t] with i hi mi gi
  have z := gi ((P i).high_ge ((P i).upper_high a (X i)))
  rw [show a - δ = r+1 by exact add_sub_cancel_right ..] at z
  apply ((Q i).r_triangle r (((P i).cut a (X i)).ext.map hi)).trans
  rw [(Q i).r_ge z, zero_add]
  exact ((Q i).r_le_mass _ _).trans (mi _)

lemma transport_low
    (t : ∀ᶠ i in U.f, ∀ ⦃p Z⦄, (P i).Low p Z → (Q i).Low (p+δ) ((F i).obj Z))
    (hl : V.Low p x) : W.Low (p+δ) y := by
  have hp := aligned_now v.bulk
  rw [W.low_iff_r]
  intro r hr
  let b := r-δ
  have hn := hp.neg_upper_of_lt tendsto_const_nhds (v.low_iff.mpr hl) (show p < b by unfold b; linarith)
  have ht := ((hp.upper _).mass_zero hn).const_mul k
  rw [mul_zero] at ht
  refine tendsto_nhds_unique (w.tendsto_r r) <|
    squeeze_zero' (Eventually.of_forall fun i => (Q i).r_nonneg _ _) ?_ ht
  filter_upwards [e, mass, t] with i hi mi gi
  have z := gi ((P i).lower_low b (X i))
  rw [show b + δ = r by exact sub_add_cancel ..] at z
  apply ((Q i).r_triangle r (((P i).cut b (X i)).ext.map hi)).trans
  rw [(Q i).r_low z, add_zero]
  exact ((Q i).r_le_mass _ _).trans (mi _)

end OAI.NumberTheory.Langlands.DSeries.Stamp

namespace OAI.NumberTheory.Langlands.BUP

open CategoryTheory DG Filter Topology

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}}
  [∀ i, Stable (C i)] {K : BUP U C}
  {s t : Series U C} {d k : ℝ}

namespace Matches

variable (m : K.Matches s)

include m in
lemma of_moves {d' k' : ℝ} (h : s.Moves t (fun _ => 𝟭 _) d k)
    (g : t.Moves s (fun _ => 𝟭 _) d' k') :
    K.Matches t where
  priced := m.priced
  bulk _ := m.bulk.trans ⟨h.bulk, g.bulk⟩
  neg _ b := (m.neg b).trans ⟨h.neg, g.neg⟩

variable (n : K.Matches t) [Law] [U.CI]

lemma stamp_exists (X : K.cat.Obj) :
    ∃ x, s.Stamp m.fare x X ∧ t.Stamp n.fare x X := by
  obtain ⟨x, ⟨e⟩⟩ := m.valid.exists_rep X
  exact ⟨x.1, (m.stamp x).of_iso e, (n.stamp x).of_iso e⟩

lemma fare_disp (h : s.Moves t (fun _ => 𝟭 _) d k) :
    m.fare.Disp n.fare d := by
  apply Price.Sends.disp
  constructor
  · intro p X y
    obtain ⟨_, v,w⟩ := m.stamp_exists n X
    exact w.ge_iff.mp (h.ge v.bulk (v.ge_iff.mpr y))
  · intro p X y
    obtain ⟨_, v,w⟩ := m.stamp_exists n X
    exact w.low_iff.mp (h.low v.bulk (v.low_iff.mpr y))


lemma fare_mass (h : s.Moves t (fun _ => 𝟭 _) d k) (X) :
    n.fare.mass X ≤ k * m.fare.mass X := by
  obtain ⟨_, v,w⟩ := m.stamp_exists n X
  rw [← v.mass, ← w.mass]
  exact h.mass v.bulk

lemma fare_error
    (e : ∀ᶠ i in U.f, ∀ X, ‖(t.d i).Z X - (s.d i).Z X‖ ≤ k * (s.d i).mass X) :
    m.fare.Error n.fare.Z k := by
  intro X
  obtain ⟨_, v,w⟩ := m.stamp_exists n X
  exact le_of_tendsto_of_tendsto (w.tendsto_Z.sub v.tendsto_Z).norm
    (v.tendsto_mass.const_mul k) (e.mono fun _ a => a _)

end Matches

namespace MatchesNow

variable {P Q : Prices C}

lemma moves_of_close (h : ∀ᶠ i in U.f, (P i).Close (Q i) d) :
    (series U P).Moves (series U Q) (fun _ => 𝟭 _) d (Real.exp d) :=
  h.mono fun _ t => Price.moves_delay (TriCat.exact_id _) t.disp.sends t.mass

lemma of_close (m : K.MatchesNow P) (h : ∀ᶠ i in U.f, (P i).Close (Q i) d) :
    K.MatchesNow Q :=
  m.of_moves (moves_of_close h) (moves_of_close (h.mono fun _ t => t.symm))


lemma fare_close [Law] [U.CI] (m : K.MatchesNow P) (n : K.MatchesNow Q)
    (h : ∀ᶠ i in U.f, (P i).Close (Q i) d) : m.fare.Close n.fare d where
  nonneg := h.exists.choose_spec.nonneg
  disp := m.fare_disp n (moves_of_close h)
  mass := m.fare_mass n (moves_of_close h)
  mass' := n.fare_mass m (moves_of_close (h.mono fun _ t => t.symm))
  error := m.fare_error n (h.mono fun _ t => t.error)
  error' := n.fare_error m (h.mono fun _ t => t.error')

end MatchesNow
end OAI.NumberTheory.Langlands.BUP


namespace OAI.NumberTheory.Langlands.DSeries.Stamp

open CategoryTheory Filter Topology

variable {I : Type*} {U : UFrame I} {C : I → TriCat.{0}} {s : DSeries U C}
  {A B : TriCat.{0}} {P : Price A} {Q : Price B} {G : A ⥤ B}
  {X : ∀ i, C i} {x : A}

lemma display (h : s.Stamp P X x) (g : P.Display Q G) :
    s.Stamp Q X (G.obj x) where
  bulk := h.bulk
  tendsto_Z := by rw [g.charge]; exact h.tendsto_Z
  tendsto_mass := by rw [g.mass]; exact h.tendsto_mass
  tendsto_r _ := by rw [g.r]; exact h.tendsto_r _

lemma phase_eq (h : s.Stamp P X x) : s.phase X = P.phase x :=
  Subtype.ext (show s.τ X = P.τ x from h.bulk.phaseLaw.unique (P.phaseLaw x) h.r)

lemma tendsto_phase (h : s.Stamp P X x) :
    Tendsto (fun i => (s.d i).phase (X i)) U.f (𝓝 (P.phase x)) := by
  rw [← h.phase_eq]
  exact h.bulk.tendsto_phase

variable {V : ∀ i, Price (C i)}

lemma tends_phase (h : (now U C V).Stamp P X x) :
    Tendsto (fun i => (V i).phase (X i)) U.f (𝓝 (P.phase x)) := by
  rw [← h.phase_eq]
  exact (aligned_now h.bulk).tendsto_phase

lemma ge_now (h : (now U C V).Stamp P X x) {p}
    (g : ∀ᶠ i in U.f, (V i).Ge p (X i)) : P.Ge p x :=
  h.ge_iff.mp ((aligned_now h.bulk).ge_of_ge tendsto_const_nhds g)

lemma low_now (h : (now U C V).Stamp P X x) {p}
    (g : ∀ᶠ i in U.f, (V i).Low p (X i)) : P.Low p x :=
  h.low_iff.mp ((aligned_now h.bulk).low_of_low tendsto_const_nhds g)

end OAI.NumberTheory.Langlands.DSeries.Stamp
