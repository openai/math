module

public import OAI.NumberTheory.Langlands.Probe.ForecastAPI
public import OAI.NumberTheory.Langlands.UFPanel
public import OAI.NumberTheory.Langlands.Probe.Forecast
public import OAI.NumberTheory.Langlands.Probe.Gauge
public import OAI.NumberTheory.Langlands.Probe.Angles
import OAI.NumberTheory.Langlands.Probe.Funding
import OAI.NumberTheory.Langlands.Probe.MeshPlans
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.PriceSector

/-!
# Finite recovery and ultrafilter boundedness

For both mesh and rational probe models.
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory

variable {ι : Type} [Fintype ι] {d : ι → ℕ} {z : ι → ℂ}
  {r : TollRate} {B : Gauge ι}

section Single

variable {C A : TriCat.{0}} {P : Price A}

namespace Forecast

variable {V : _ → Price C} {Γ : (ι → ℤ) → C ⥤ A}
  (h : Forecast d Γ P V r) (hz : z ∈ upper)
include h hz

lemma sends_eval (x) : (V z).Sends P (Γ x) (dim d) where
  ge _ _ e _ p := h.eval_ge hz x e (p.trans_le (sub_le_sub_left (right_le _ hz _) _))
  low _ _ e := P.low_mono (h.eval_low hz x e) (add_le_add le_rfl (left_le _ hz _))

lemma band {a b X} (x)
    (e : ∀ y ∈ box d x, P.Ioc a b ((Γ y).obj X)) :
    (V z).Ioc (a - (dim d + 1 : ℝ)) (b + (dim d + 1 : ℝ)) X := by
  constructor
  · let y := fun i => x i + d i
    refine (h.redeem hz).ge (p := a) y (fun j hj p hp => ?_)
      (by linarith [left_le d hz (realInt y)])
    refine P.high_mono (e _ ?_).1 (by linarith [toll_nonneg hj])
    intro i
    rw [Pi.sub_apply]; unfold y
    have := box_zero.mp hj i
    omega


  · refine (V z).low_mono ((h.redeem hz).low (p := b) x (fun j hj => ?_))
      (by linarith [right_le d hz (realInt x)])
    refine P.low_mono (e _ ?_).2 (by linarith [toll_nonneg hj])
    intro i
    rw [Pi.add_apply]
    have := box_zero.mp hj i
    omega
end Forecast

variable {Γ : (ι → ℚ) → C ⥤ A}

lemma View.sends_eval {V} (h : View d Γ P V) (hz : z ∈ upper) (x) :
    (V z).Sends P (Γ x) (dim d) where
  ge _ _ e _ p := h.eval_ge hz x e (p.trans_le (sub_le_sub_left (right_le _ hz _) _))
  low _ _ e := P.low_mono (h.eval_low hz x e) (add_le_add le_rfl (left_le _ hz _))

lemma Funded.band {V : Price C} (h : Funded d B Γ P V z) (hz : z ∈ upper)
    (x) {r δ} (hr : 0 < r) (hδ : 0 < δ) {X a b}
    (e : ∀ t ∈ B.tests z x r δ, P.Ioc a b ((Γ t).obj X)) :
    V.Ioc (a - (dim d + δ : ℝ)) (b + (dim d + δ : ℝ)) X := by
  constructor
  · have tail := h.recover_lower x hr hδ X a le_rfl fun t ht =>
      (P.mass_of_isZero (P.lower_zero (e t ht).1)).le
    rw [mul_zero] at tail
    exact V.high_mono ((V.cut _ X).high_iff.mpr (V.mass_eq_zero_iff.mp
      (le_antisymm tail (V.mass_nonneg _)))) (by linarith [left_le d hz x])

  · have tail := h.recover_upper x hr hδ X b le_rfl fun t ht =>
      (P.mass_of_isZero (P.upper_zero (e t ht).2)).le
    rw [mul_zero] at tail
    exact V.low_mono ((V.cut _ X).low_iff.mpr (V.mass_eq_zero_iff.mp
      (le_antisymm tail (V.mass_nonneg _)))) (by linarith [right_le d hz x])

end Single


variable {I : Type} {C A : I → TriCat.{0}} {P : ∀ i, Price (A i)}
  {V : ∀ i, (ι → ℂ) → Price (C i)}

private lemma find_read {J H : Type} {read : J → H} {s : Set H} (f : s.Finite)
    (g : s ⊆ Set.range read) : ∃ t : Finset J, ∀ y ∈ s, ∃ j ∈ t, read j = y := by
  let := f.fintype
  choose j hj using fun y : s => g y.2
  exact ⟨(Set.finite_range j).toFinset, fun _ hy => ⟨_, (Set.Finite.mem_toFinset _).mpr
    (Set.mem_range_self ..), hj ⟨_,hy⟩⟩⟩

/-- A set of readings of an integer forecast, hitting a box. -/
lemma till_of_box {Γ : ∀ i, (ι → ℤ) → C i ⥤ A i}
    (h : ∀ i, Forecast d (Γ i) (P i) (V i) r) (hz : z ∈ upper)
    {J : Type} (read : J → ι → ℤ) (x) (g : box d x ⊆ Set.range read) :
    Till (fun i => V i z) P (fun i j => Γ i (read j)) := by
  obtain ⟨s, f⟩ := find_read (box_finite d x) g
  refine {
    exact := fun i _ => (h i).exact _
    sends := fun _ => ⟨_, fun i => (h i).sends_eval hz _⟩
    eval_mass := fun j => ?_
    recover_band := ⟨s, dim d + 1, fun i X a b e => (h i).band hz x (fun y hy => ?_)⟩
    recover_mass := ?_
  }
  · obtain ⟨R,b⟩ := exists_temperate z (read j)
    exact ⟨_, r.pos R, fun i => ((h i).meter hz).eval b⟩
  · obtain ⟨j,hj,rfl⟩ := f y hy
    exact e j hj
  · obtain ⟨R,b⟩ := exists_temperate z x
    refine ⟨s, _, r.pos R, fun i X _ p e =>
      ((h i).meter hz).recover b X p (fun y hy => ?_)⟩
    obtain ⟨j,hj,rfl⟩ := f y hy
    exact e j hj


lemma till_of_forecast {Γ : ∀ i, (ι → ℤ) → C i ⥤ A i}
    (h : ∀ i, Forecast d (Γ i) (P i) (V i) r) (hz : z ∈ upper) :
    Till (fun i => V i z) P Γ :=
  till_of_box h hz id 0 (fun y _ => ⟨y,rfl⟩)

variable {Γ : ∀ i, (ι → ℚ) → C i ⥤ A i}
    (h : ∀ i, View d (Γ i) (P i) (V i)) (hz : z ∈ upper)
    (f : ∀ i, Funded d B (Γ i) (P i) (V i z) z)

include h hz f

lemma till_of_tests (x) {r δ} (hr : 0 < r) (hδ : 0 < δ)
    {J : Type} (read : J → ι → ℚ) (g : ↑(B.tests z x r δ) ⊆ Set.range read) :
    Till (fun i => V i z) P (fun i j => Γ i (read j)) := by
  obtain ⟨s,t⟩ := find_read (Finset.finite_toSet _) g
  refine {
    exact := fun i _ => (h i).exact _
    sends := fun _ => ⟨_, fun i => (h i).sends_eval hz _⟩
    eval_mass := fun j => ⟨_, B.range_pos z ‖real (read j)‖,
      fun i => (f i).range hz (norm_le_pi_norm (real (read j)))⟩
    recover_band := ⟨s, dim d + δ, fun i X a b e =>
      (f i).band hz x hr hδ (fun y hy => ?_)⟩
    recover_mass := ⟨s, _, B.recover_pos z x r δ, fun i X _ p e =>
      (f i).recover x hr hδ X p (fun y hy => ?_)⟩
  }

  all_goals
    obtain ⟨j,hj,rfl⟩ := t y hy
    exact e j hj

lemma till_of_view : Till (fun i => V i z) P Γ :=
  till_of_tests h hz f 0 one_pos one_pos id (fun y _ => ⟨y,rfl⟩)

open Topology

lemma till_of_mem [Nonempty I] {J : Type} (read : J → ι → ℚ)
    (y) (t : Set.range read ∈ 𝓝 y) :
    Till (fun i => V i z) P (fun i j => Γ i (read j)) := by
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp t
  exact till_of_tests h hz f (real y) hr one_pos read
    (fun _ hx => b ((f (Classical.arbitrary I)).dist_tests y hr one_pos hx))

end OAI.NumberTheory.Langlands.Probe


namespace OAI.NumberTheory.Langlands.BUP

open DG Probe _root_.CategoryTheory Topology

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {ι : Type} [Fintype ι] (d : ι → ℕ)

/-- Family of complete prices. -/
abbrev Firms (C : I → DGCat.{0}) [∀ i, Stable (C i)] :=
  ∀ i, {p : Price (C i).triCat // p.Complete}

namespace Firms

variable (P : Firms C)

abbrev plain : Prices C := fun i => (P i).val

section
variable [ForecastAPI]

/-- Family of probe prices on the integer mesh. -/
abbrev integer (z : ι → ℂ) : Prices (fun i => Probe.cat ℤ d (C i)) :=
  fun i => meshPrice d (P i) z

lemma box_till {z} (hz : z ∈ upper) (x) :
    Till (P.integer d z) P.plain (fun i (y : box d x) => tests ℤ d (C i) y.1) :=
  till_of_box (fun i => meshForecast d (P i)) hz _ x (fun _ hy => ⟨⟨_,hy⟩,rfl⟩)

lemma integer_till {z} (hz : z ∈ upper) :
    Till (P.integer d z) P.plain (fun i => tests ℤ d (C i)) :=
  till_of_forecast (fun i => meshForecast d (P i)) hz
end

section
variable [PricingAPI]

/-- Family of rational probe prices. -/
abbrev rational (z : ι → ℂ) : Prices (fun i => Probe.cat ℚ d (C i)) :=
  fun i => Probe.price d (P i) z

variable [FundingAPI]


lemma near_till [Nonempty I] {z} (hz : z ∈ upper) (x) {s} (hs : s ∈ 𝓝 x) :
    Till (P.rational d z) P.plain (fun i (y : s) => tests ℚ d (C i) y.1) :=
  till_of_mem (fun i => (Probe.model d (P i)).toView) hz
    (fun _ => funded d _ hz) _ x (by simpa)

lemma rational_till {z} (hz : z ∈ upper) :
    Till (P.rational d z) P.plain (fun i => tests ℚ d (C i)) :=
  till_of_view (fun i => (Probe.model d (P i)).toView) hz (fun _ => funded d _ hz)
end

end Firms

variable {K : BUP U C} {P : Firms C}

namespace MatchesNow

variable (m : K.MatchesNow P.plain)
  {z : ι → ℂ}

include m

section
variable [ForecastAPI]

lemma panel_integer (hz : z ∈ upper) :
    (K.panel ℤ d).MatchesNow (P.integer d z) :=
  m.of_till (P.integer_till d hz)

variable {d}

lemma bulk_of_box {X} (x) (t : ∀ y ∈ box d x, K.Bulk (fun i => (X i).ob (corner d y))) :
    (K.panel ℤ d).Bulk X := by
  have a : (fun _ : ι => Complex.I) ∈ upper := fun _ => Complex.I_im ▸ one_pos
  refine (m.panel_integer d a).bulk.mpr ?_
  exact ((P.box_till d a x).bulk_iff U).mpr (fun y => m.bulk.mp (t y.1 y.2))

end

section
variable [PricingAPI] [FundingAPI]

lemma panel_rational (hz : z ∈ upper) :
    (K.panel ℚ d).MatchesNow (P.rational d z) :=
  m.of_till (P.rational_till d hz)


variable {d}

lemma bulk_of_near {X} (x) {s} (hs : s ∈ 𝓝 x)
    (t : ∀ y ∈ s, K.Bulk (fun i => (X i).ob (corner d y))) :
    (K.panel ℚ d).Bulk X := by
  have a : (fun _ : ι => Complex.I) ∈ upper := fun _ => Complex.I_im ▸ one_pos
  refine (m.panel_rational d a).bulk.mpr ?_
  have : Nonempty I := U.nonempty
  exact ((P.near_till d a x hs).bulk_iff U).mpr (fun y => m.bulk.mp (t y.1 y.2))

end
end MatchesNow
end OAI.NumberTheory.Langlands.BUP
