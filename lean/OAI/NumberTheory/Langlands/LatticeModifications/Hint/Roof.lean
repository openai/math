module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Cast
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Camera
import OAI.NumberTheory.Langlands.LatticeModifications.Hint.Light
import OAI.NumberTheory.Langlands.LatticeModifications.Hint.Scene
import OAI.NumberTheory.Langlands.LatticeModifications.Hint.Unveil
import OAI.NumberTheory.Langlands.LatticeModifications.Hint.Climb
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Contact
import OAI.NumberTheory.Langlands.LatticeModifications.Arrangement.Profile
import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsNeutral
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedRoom

/-!
A neutral rank-one profile has an even number of legs:
the signed count is zero.
-/

section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hint

variable {n : ℕ} {E Leg : Type} [Fintype Leg]

private lemma signed_count (w : List (Step n E)) (hw : ∀ s ∈ w, s.rank = 1) :
    (w.length : ℤ) % 2 = (Step.chargeSum w (fun _ => 1)) % 2 := by
  induction w with
  | nil => rfl
  | cons s t ih =>
    have g : Step.chargeSum (s::t) (fun _ => 1) =
        s.charge + Step.chargeSum t (fun _ => 1) := by simp [Step.chargeSum]
    rw [g, Step.charge, hw s (by simp), List.length_cons]
    specialize ih (fun x hx => hw x (by simp [hx]))
    split <;> omega

lemma parity (A : Arrangement n E Leg) {σ} (h : Neutral σ A.word) :
    Even (∑ i, A.clock.dim (.inl i)) := by
  have ranks : ∀ s ∈ A.word, s.rank = 1 := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
    exact A.rank_one _
  have num := signed_count A.word ranks
  rw [h _ (fun _ => rfl)] at num
  have ev : Even A.word.length := Nat.even_iff.mpr (by omega)
  have eq : A.word.length = Fintype.card Leg := by
    exact (Fintype.card_fin _).symm.trans (Fintype.card_congr A.legEquiv)
  change Even (∑ _ : Leg, (n-1))
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← eq]
  exact ev.mul_right _

end OAI.NumberTheory.Langlands.LatticeModifications.Hint
end

/-!
Daylight roof given Camera.
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hint

open Anchor

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {a : S.QuakeShape} {b : Banner l a} {K : Set S.clock.Color} {R : ℝ}
  {I : Type} {e : Episode I l a}

open Filter _root_.Topology

private lemma even (valid : e.Valid b K) :
    Even (∑ i, S.clock.dim (.inl i)) :=
  parity (a.arr false) ((valid.season b.x (by simp [valid.partition.slots])).legal.neutral false)

variable [GenericKit.{0}] [Serre.Available.{0}]
  {L : LabelKit} {B : RateAtlas L} {H : Fleet B p}
  {T : H.Round I} {v : Viewport e.U}

private lemma scan (cam : Worth.Camera H l)
    (law : b.Law K R) (valid : e.Valid b K)
    (room : ∀ i, 2*b.j ≤ (dummy l a).gap e.polar i * b.w i)
    (hv : T.Valid e.r e.U e.A) (one : ∀ i, v.width i = 1)
    (s : ℝ) (hs : 0 < s) (lt : s < b.j)
    (t : ℝ) (ht : 0 < t) (Ω : Plaque S) :
    TailLE ((T.cap e.r e.A).reel hv v (e.r.Home e.U e.A) b.x b.z b.w t Ω (s*t)) ⊥
      (e.sigma * area Ω * e.fore b s) := by
  have := valid.ci
  have reels := cam.reel _ _ one valid.valid hv valid.season
  refine unveil law.native.pos ht s _ _ (reels _ _ _ _ _ _) ?_
  intro Δ pos
  have nearby : ∀ᶠ w in 𝓝 b.w, ∀ i, 2*s < (dummy l a).gap e.polar i * w i :=
    eventually_all.mpr fun i => (isOpen_lt continuous_const
      (continuous_const.mul (continuous_apply i))).mem_nhds
        ((mul_lt_mul_of_pos_left lt (by norm_num)).trans_le (room i))
  filter_upwards [nearby, law.native.has_room] with w gap native rat
  refine ⟨reels _ _ _ _ _ _, ?_⟩
  have sane : (spire e b w).Sane := ⟨law.ne, law.ordinary, native⟩
  let price := ClockData.PeakWidth.mk e.polar s (s+1) (s+1)
  have wide : (PeakRent.standard (spire e b w) 1).Wide price := by
    rw [PeakRent.standard_wide_iff sane]
    refine ⟨hs, ?_, ?_, gap⟩ <;> simp [price]
  exact cam.bound _ _ one valid.valid hv valid.season sane (stays valid w)
    valid.partition.slots (twins valid w)
    (fun i => (rat i).imp (fun _ => Eq.symm))
    (PeakRent.standard_valid sane one_pos) wide (polar e) ht Δ pos

theorem roofs (S : FieldSetup F) (hd : 0 < S.clock.totalDim) :
    ∃ D : Daylight S, ∀ {p : Nat.Primes} {K : LabelKit} {R : RateAtlas K}
      {H : Fleet R p} {l : S.Scope p}, Worth.Camera H l → Anchor.Roof H l D := by
  obtain ⟨δ, d, mono⟩ := climb S.clock hd
  obtain ⟨D, lightD⟩ := light S d
  refine ⟨D, ?_⟩
  intro p L B H l cam a b K R law I e valid thru T hv
  have clear := lightD.clears law valid thru
  constructor
  · exact mono _ _ _ (even valid) law.native.pos
      (fun i => (clear i).1) (fun i => (clear i).2.1)
  · intro v one j t hj ht Ω has
    have cont : Continuous (e.fore b) := by
      apply continuous_iff_continuousAt.mpr
      intro i
      exact S.clock.tendsto_contact tendsto_const_nhds tendsto_const_nhds tendsto_id
        (fun i => (law.native.pos i).ne')
    have bd := fill ht hj.1 (f := fun s => e.sigma * area Ω * e.fore b s)
      (continuous_const.mul cont) has
      (fun s hs le => scan cam law valid (fun i => (clear i).2.2)
        hv one s hs (le.trans_lt hj.2) t ht Ω)
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm t] at bd
    exact bd

end OAI.NumberTheory.Langlands.LatticeModifications.Hint
