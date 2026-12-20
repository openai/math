module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Range
public import OAI.NumberTheory.RankCircuits.XL.Gal.Tilt
public import OAI.NumberTheory.RankCircuits.XL.Gal.Tick
public import OAI.NumberTheory.RankCircuits.XL.Gal.Motion

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


variable {p q : Nat.Primes} {ι : Type}
variable {G : Type} [Group G] [TopologicalSpace G] {χ : G →* ℤ_[p]ˣ} {r : Resid χ}

def pool (z : ι → Lifting r) : Subalgebra ℤ_[p] (ι → QL p) :=
  Algebra.adjoin ℤ_[p] {f | ∃ g i j, f = fun k => (z k).rho g i j}

lemma pool_le {z : ι → Lifting r} {R : Subalgebra ℤ_[p] (ι → QL p)} :
    pool z ≤ R ↔ EntriesIn R z := by
  rw [pool, Algebra.adjoin_le_iff]
  exact ⟨fun h g i j => h ⟨g,i,j,rfl⟩, by rintro h _ ⟨g,i,j,rfl⟩; exact h g i j⟩

lemma pool_in (z : ι → Lifting r) : EntriesIn (pool z) z := pool_le.mp le_rfl

lemma pool_dry (z : ι → Lifting r) : Dry (pool z) := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨g,i,j,rfl⟩
    exact ⟨_, fun k => (z k).reduction g i j⟩
  | algebraMap u => exact ⟨_, fun _ => ink_reduces u⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨_, fun i => (ha i).add (hb i)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨_, fun i => (ha i).mul (hb i)⟩

lemma pool_fg [Finite ι] [ContinuousMul G] [BaireSpace G] [CompactSpace G]
    (z : ι → Lifting r) : (pool z).toSubmodule.FG := by
  choose E hfin he using fun i => ql_matrix_range (z i).rho (z i).continuous
  apply (mint_fg E hfin).of_le
  change pool z ≤ mint E
  exact pool_le.mpr fun g i j => mem_mint.mpr fun k =>
    ⟨he k g i j, ((z k).reduction g i j).norm_le⟩

lemma pool_compact [Finite ι] [ContinuousMul G] [BaireSpace G] [CompactSpace G]
    (z : ι → Lifting r) : IsCompact (pool z : Set (ι → QL p)) :=
  sample_compact (pool_fg z)

namespace Tap

variable {z : ι → Lifting r} (T : Tap (pool z))

/-- The perturbation measured by the derivation. -/
def jet (g : G) : Mat (ZMod p) := T.md (fun i => (z i).rho g)

lemma jet_tick (g : G) : T.MTick (fun i => (z i).rho g) (r.rho g) (T.jet g) :=
  T.mat_tick (pool_in z g) (fun i => (z i).reduction g)

lemma jet_trace (g : G) : T.Tick (fun i => (z i).tr g) (r.tr g) ((T.jet g).trace) :=
  (T.jet_tick g).trace

lemma jet_zero : T.jet = 0 ↔ EntriesIn T.ker z :=
  funext_iff.trans (forall_congr' fun g => (T.jet_tick g).zero_iff)

theorem isJet : r.Jet T.jet := by
  refine ⟨continuous_matrix (fun i j => ?_), fun g h => ?_, fun g => ?_⟩
  · exact T.continuous.comp_continuous
      (continuous_pi fun k => (z k).continuous.matrix_elem i j) (fun g => pool_in z g i j)
  · exact (T.jet_tick _).match_d ((T.jet_tick g).mul (T.jet_tick h))
      (fun _ => map_mul ..)
  · let u := matLift (r.rho g⁻¹)
    have h := (T.jet_tick g).mul (T.mat_ink u)
    have hu : PadicInt.toZMod.mapMatrix u = r.rho g⁻¹ := matLift_red _
    rw [hu, ← map_mul, mul_inv_cancel, map_one, mul_zero, add_zero] at h
    apply h.det_one.match_d (T.ink_tick ((χ g : ℤ_[p]) * u.det))
    intro i
    rw [Matrix.det_mul, (z i).det, map_mul, RingHom.map_det]

end Tap

/-- Generation criterion: test on the possible infinitesimal perturbations. -/
theorem pool_test [Finite ι] [ContinuousMul G] [BaireSpace G] [CompactSpace G]
    {z : ι → Lifting r} {R : Subalgebra ℤ_[p] (ι → QL p)}
    (h : ∀ T : Tap (pool z), pool z ⊓ R ≤ T.ker → T.jet = 0) :
    EntriesIn R z := by
  rw [← pool_le]
  by_contra hn
  obtain ⟨T, ⟨x,hx,ne⟩, hd⟩ := Tap.separation (pool_fg z) (pool_dry z) R hn
  have hj := h T (fun y hy => ⟨hy.1, hd y hy.1 hy.2⟩)
  have he : pool z ≤ T.ker := pool_le.mpr (T.jet_zero.mp hj)
  exact ne (he hx).2

end OAI.NumberTheory.RankCircuits.XL.Gal
