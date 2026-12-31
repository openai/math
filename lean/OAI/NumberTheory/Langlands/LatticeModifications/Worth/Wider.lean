module

public import OAI.NumberTheory.Langlands.LatticeModifications.EaglePath
public import OAI.NumberTheory.Langlands.LatticeModifications.Perennial
import OAI.NumberTheory.Langlands.LatticeModifications.CrownDawn
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Contact
import OAI.NumberTheory.Langlands.LatticeModifications.Feather

/-!
# Access at a strict aperture

It suffices to estimate at slightly higher apertures, accessing
an Eagle path of any required threshold.
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

open Filter _root_.Topology Wall ClockData.PeakWidth

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {s : Spire l} {d : PeakRent s}

lemma access (ok : s.q.InSeason) (hs : s.Sane) (rat : s.Rational)
    (rent : d.Valid) (b : Shape (l.roster Unit) → ℕ) :
    ∃ t : EaglePath s, t.Valid ∧ t.rent = d ∧ b t.air.shape ≤ t.D.floor := by
  have n : s.Neutral := ok.legal.neutral
  obtain ⟨u,hu,_,_⟩ := Rise.issue_signet (s.stamps n)
    (fun _ => ok.standard) (fun _ => ok.divided)
  let D : Diadem (s.rise n) := ⟨u,b (s.q.oneShape false (n false))⟩
  obtain ⟨_,ht⟩ := EaglePath.exists_path hs rat (D := D) hu rent
  exact ⟨_,ht,rfl,le_rfl⟩

lemma wider (hs : s.Sane) {z} (wide : d.Wide z) {ε : ℝ} (hε : 0 < ε) :
    ∃ y, d.Wide y ∧ total y = total z ∧ ap z < ap y ∧ raw s.w y < raw s.w z + ε := by
  let g := 𝓝[>] (ap z)
  let f j := mk (total z) j (mx z) (my z)
  have t : Tendsto id g (𝓝 (ap z)) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have u : Tendsto f g (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    rintro (_|(_|_|_))
    exacts [tendsto_const_nhds,t,tendsto_const_nhds,tendsto_const_nhds]
  have v : Tendsto (fun j => raw s.w (f j)) g (𝓝 (raw s.w z)) :=
    S.clock.tendsto_contact tendsto_const_nhds tendsto_const_nhds t
      (fun i => (hs.native.pos i).ne')
  obtain ⟨j,hj,hw,hp⟩ := (show ∀ᶠ j in g, ap z < j ∧ d.Wide (f j) ∧
      raw s.w (f j) < raw s.w z + ε from
    Eventually.and self_mem_nhdsWithin ((u.eventually wide.eventually).and
      (v.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))))).exists
  exact ⟨_,hw,rfl,hj,hp⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Worth
