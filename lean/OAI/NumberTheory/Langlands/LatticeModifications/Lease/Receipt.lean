module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Cistern
public import OAI.NumberTheory.Langlands.LatticeModifications.PointLease
import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Valid

/-!
# A single-camera sensor from annual masks

As in Rack and Launch but directly at the local lease —
ordinary assay arrays only; no remote synchronization.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Point Filter

namespace Lease

open CategoryTheory.Langlands

variable {I : Type} [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type} {c : Capsule C sites} {L : Lease c}

/-- Uniform leakage bound. -/
def Shades (L : Lease c) (U : UFrame I) (j : ℝ) (a : ∀ i, Camera (c.bundle i)) : Prop :=
  ∀ b > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in U.f, ∀ d ≥ b, ∀ x ∈ L.area i d,
    rk ((a i).push (j*d) (genRed _ (c.cut i x))) ≤ ε * c.mass i * d

lemma sensor {U : UFrame I} [U.CI] [Serre.Available.{0}] {j r η : ℝ} {a}
    (shade : L.Shades U j a) (pos : 0 < j) (full : L.job.Full U j)
    {ok : ℕ → ∀ i, sites i → Prop}
    (mono : ∀ {m n}, m ≤ n → ∀ i x, ok m i x → ok n i x)
    (tier : ∃ n, ∀ᶠ i in U.f, ∀ d > 0, ∀ x ∈ L.area i d, ok n i x)
    (paid : c.Paid U ok r) {hc : c.Valid U}
    {v : Viewport U} (width : ∀ i, v.width i = 1)
    (earn : Freshet (pool hc v a) (watershed U ok) (r - (L.r j + η))) :
    ∃ k, L.job.Small U j k η ∧ L.job.Strong U j k ∧ L.job.Captures U j k η := by
  have win : ∃ w, c.Award U ok r w := by
    refine paid.upper.exists_valid ?_ (.of_forall c.mass_pos) (.of_forall c.unit_pos)
      ?_ (.of_forall fun _ => rk_nonneg _)
    · exact .of_forall fun i _ _ h => Set.image_mono fun x hx => mono h i x hx
    obtain ⟨k,h⟩ := hc.mass_le
    exact ⟨max k 1, lt_max_of_lt_right one_pos, h.mono fun i hi =>
      hi.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (c.unit_pos i).le)⟩
  obtain ⟨w,hw⟩ := win
  let s i := (a i).sieve (w i)
  have safe : L.job.Safe U j s := by
    intro b hb ε he
    obtain ⟨n,hn⟩ := tier
    filter_upwards [shade b hb _ (half_pos he), hw.hits n (ε/2/j) (by positivity),hn]
      with i leak hits wk d hd
    rintro _ ⟨x,hx,rfl⟩
    have dp := hb.trans_le hd
    have pw := mul_nonneg pos.le dp.le
    have hi := hits (c.cut i x) ⟨x,wk d dp x hx,rfl⟩
    refine (Camera.guard ..).trans ((add_le_add
      ((PointJob.scaledGap _ _ pw).trans (mul_le_mul_of_nonneg_left hi pw))
      (leak d hd x hx)).trans_eq ?_)
    change _ = ε * c.mass i * d
    field_simp; ring
  have sc : L.job.LeanScreen U j s η := by
    intro b hb ε he
    have lo := flooded hc v a width paid ⟨_,hw⟩ _ earn hw.hits b hb _ (half_pos he)
    filter_upwards [hw.fits _ (half_pos he), lo] with i fit bound d hd
    have dn := (hb.trans_le hd).le
    dsimp only [s]
    rw [Camera.receipt, PointJob.weight _ dn]
    refine (sub_le_sub (mul_le_mul_of_nonneg_left fit dn) (bound d hd)).trans_eq ?_
    change _ = d * ((L.r j + η + ε) * c.unit i)
    ring
  exact ⟨_,sc.small,safe.strong (L.positive _) pos,safe.captures sc (L.positive _) pos full⟩

end Lease

end OAI.NumberTheory.Langlands.LatticeModifications
