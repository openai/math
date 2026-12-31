module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Recipe
import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Needle

/-!
# Criterion for matching, via lattice distances
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open CategoryTheory.Langlands

open Duration Supply ArithmeticIntersections Arith

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}

variable [LengthComplete B.R.G]
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {Z : Finset ℕ}
variable [GenericKit.{0}] [VelocityKit.{0}] [SlopeTensor B.R] [NeutralTensor B.R]
  [(B.prime p).Central]

section
variable (f : Festival B T R) (e : EncoreSeat (B.prime p))
variable (t : Terrain l y) (w : Sigils) (P : t.venue.Pose Z) (d : Badge → ℝ)

/-- Distance in the feedback calculation. -/
abbrev discrepancy (Ω h : ℝ) :=
  rdist (packet 0 (Duration.read f e (plate f t w P d)) h)
    (cash (row f e S w) (genTail Ω h ((vox f e).rect t w P)))

lemma discrepancy_restrict (Ω h) {Z'} (hz : Z' ⊆ Z) (hs : ∀ i ∈ w, i.1.slot ∈ Z') :
    discrepancy f e t w (P.restrict hz) d Ω h = discrepancy f e t w P d Ω h := by
  unfold discrepancy
  rw [plate_restrict _ _ _ _ _ _ hs, Terrain.rect_restrict ..]
  exact hs

variable [Complete B.R]

lemma rdist_inscription (hd : ∀ b ∈ w.forget, 0 ≤ d b)
    {Ω h : ℝ} (hn : 0 ≤ Ω) (hw : h ≤ Ω) :
    rdist ((inscription f e l y).sample t w P d Ω h) (needle (vox f e) t w P Ω h) =
      discrepancy f e t w P d Ω h := by
  have dim : (row f e S w).dim = 1 := (e.s.rows.row_dim _).trans (f.lift.dim ..)
  unfold discrepancy
  erw [← read_printout, ← cash_inscription f e t w P d hd hn hw,
    rdist, rdist, gap_cash_lim _ hn, gap_cash_lim _ hn,
    dim, inv_one, one_mul, one_mul, needle_eq _ _ _ hw]
  rfl

end

variable (f : Festival B T R) (e : EncoreSeat (B.prime p)) (t : Terrain l y)

/-- A pointwise version of Thin, on this word. -/
def Fair (A : Badges) (z : Badge → ℕ) (n : ℕ) (ε : ℝ) : Prop :=
  let m := (Terrain.lens z).micro
  ∀ X : t.poses A, X.Tier n → X.Inside Badge.chip m A →
    ∀ {H}, 0 < H → ∀ d, (∀ b ∈ A, (m b).peak * H ≤ d b) →
      ∀ {Ω h}, 0 ≤ Ω → h ≤ Ω → h ≤ H →
        discrepancy f e t (A.withZoom z) X d Ω h ≤
          ε * ((⊤ : Reserve).mass A m * t.sched.weight A) * max h 0

variable {f e t}

lemma Fair.matches_sample [Complete B.R] {A : Badges} {z} {n ε} (g : Fair f e t A z n ε) :
    (inscription f e l y).Match t (A.withZoom z) n ε := by
  intro Z hZ P hp Ω H h hΩ hH hh hh' d hd
  suffices u : rdist _ _ ≤ _ from
    ⟨(gap_le_rdist ..).trans u, (gap_le_rdist ..).trans ((rdist_comm ..).le.trans u)⟩
  have pos : ∀ b ∈ (A.withZoom z).forget, 0 ≤ d b :=
    fun b hb => (mul_pos (Micro.peak_pos _) hH).le.trans (hd b hb)
  rw [rdist_inscription _ _ _ _ _ _ pos hΩ.le hh]
  rw [Terrain.allows_withZoom] at hp
  rw [Badges.forget_withZoom] at hZ
  rw [← discrepancy_restrict _ _ _ _ _ _ _ _ hZ]
  · have dur : ∀ b ∈ A, ((Terrain.lens z).micro b).peak * H ≤ d b := by
      intro b hb
      have k := hd b (by simpa)
      rw [Sigils.micro_withZoom _ _ hb] at k
      exact k
    apply (g _ (hp.1.restrict hZ) (hp.2.restrict hZ) hH d dur hΩ.le hh hh').trans_eq
    simp [Sigils.mass_withZoom, Schedule.weight]
  · intro i hi
    have hi' : i.1 ∈ A := by
      have him : i.1 ∈ (A.withZoom z).forget := Finset.mem_image_of_mem Prod.fst hi
      simpa using him
    exact Finset.mem_image_of_mem Badge.slot hi'

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
