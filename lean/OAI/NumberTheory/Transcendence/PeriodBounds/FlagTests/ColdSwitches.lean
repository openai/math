module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.VaryingBenchmark
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdModels
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.NormalizedGenerators

/-!
# Switches in cold models

Taking limits inner first. For switch volumes the lattice
measurement thus agrees with deterministic scored volumes
(even on non-rational tensors when realizations are correctly
interpreted). Adapts Conjecture.Template.Close.PeriodDetection etc.
(also compare GHZ.Bin `firm`, `isScore` for the locality check).

Variation generalization across the FlagTests modules adapts
the previous fixed-benchmark versions from this same tree.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open OAI.NumberTheory.Transcendence.Schanuel Presentation Tensor Tensor.Flat
open Filter Topology OAI.NumberTheory.Transcendence.PeriodRelations.Score
open GHZ (Bin Tile)

section
variable {X : Type} {p q : Tile X}

lemma entries_bin {P : ℂ → Prop} (zero : P 0) (hp : ∀ i j, P (p.gen.mat i j))
    (hq : ∀ i j, P (q.gen.mat i j))
    (b : Bin p.gen.portLayout q.gen.portLayout) (x j) : P ((b.gen p q).mat x j) := by
  change P (b.fill _ _ _ _)
  by_cases h : j ∈ Set.range b.ports
  · rcases h with ⟨(j|j),rfl⟩
    · rw [show b.ports (.inl j) = b.inL j from rfl, Bin.fill_inL]
      exact hp _ _
    · rw [show b.ports (.inr j) = b.inR j from rfl, Bin.fill_inR]
      exact hq _ _
  rw [b.fill_void _ _ _ h]
  exact zero

lemma inMat_bin {R : Subfield ℂ} (hp : InMat R p.gen.mat) (hq : InMat R q.gen.mat)
    (b : Bin p.gen.portLayout q.gen.portLayout) :
    InMat R (b.gen p q).mat :=
  entries_bin (P := (· ∈ R)) (zero_mem _) hp hq b

variable [Fintype X]

lemma map_bin (σ : ℂ →+* ℂ) (b : Bin p.gen.portLayout q.gen.portLayout) :
    (b.gen p q).mat.map σ = (b.gen (voyage σ p) (voyage σ q)).mat := by
  ext i j
  change σ (b.fill _ _ i j) = b.fill _ _ i j
  by_cases h : j ∈ Set.range b.ports
  · rcases h with ⟨(j|j),rfl⟩
    · rw [show b.ports (.inl j) = b.inL j from rfl, Bin.fill_inL, Bin.fill_inL]
      rfl
    · rw [show b.ports (.inr j) = b.inR j from rfl, Bin.fill_inR, Bin.fill_inR]
      rfl
  rw [b.fill_void _ _ _ h,b.fill_void _ _ _ h,map_zero]

lemma voyage_thaw_bin (σ) (b : Bin p.gen.portLayout q.gen.portLayout) (t s : ℝ) :
    (voyage σ ⟨b.gen p q,0⟩).gen.thaw t (b.score p q s) =
      ticker (voyage σ p) (voyage σ q) b .arch t s := by
  refine GHZ.gen_ext rfl (heq_of_eq (Matrix.ext fun x j => ?_))
  rw [ticker_mat, ← map_bin]
  rfl

lemma voyage_thaw_rat (σ) (g : Gen X) (h : InMat ⊥ g.mat)
    (t) (s : g.portLayout.port → ℝ) :
    (voyage σ ⟨g,0⟩).gen.thaw t s = g.thaw t s := by
  refine GHZ.gen_ext rfl (heq_of_eq (Matrix.ext fun x j => ?_))
  exact congrArg (_ * ·) ((bot_le : ⊥ ≤ σ.eqLocusField (.id ℂ)) (h x j))

end

namespace ColdModel

variable {ι : Type} {m : ValuedScale ι} {b : ColdModel m}
variable {σ : (Σ i, b.J i) → (ℂ →+* ℂ)}

section
variable {v : ι → Profile} {R : ι → Subfield ℂ}

def FullPriceConvergence (b : ColdModel m) (v : ι → Profile) (R : ι → Subfield ℂ)
    (σ : (Σ i, b.J i) → (ℂ →+* ℂ)) : Prop :=
  ∀ (i : ι) {X : Type} [Fintype X] [Nonempty X]
    (g : Gen X) (_hg : InMat (R i) g.mat)
    (s : g.portLayout.port → ℝ) (_hs : IsScore g.portLayout.net s) (d : Side),
    Tendsto (fun j => ((voyage (σ ⟨i,j⟩) ⟨g,0⟩).gen.thaw (b.t ⟨i,j⟩) s).vol (b.bell ⟨i,j⟩ d))
      (b.inner i) (𝓝 (g.coldVolume (v i) d s))

lemma FullPriceConvergence.atSide (h : b.FullPriceConvergence v R σ) (d : ι → Side) :
    ({b with side := d} : ColdModel m).VaryingPriceConvergence v R σ := by
  intro i _ _ _ g hg s hs _
  exact h i g hg s hs _

lemma FullPriceConvergence.rat (h : b.FullPriceConvergence v R σ) :
    b.FullPriceConvergence v (fun _ => ⊥) (fun _ => .id _) := by
  intro i X _ _ g hg s hs d
  refine (h i g (fun x j => (bot_le : ⊥ ≤ R i) (hg x j)) s hs d).congr fun j => ?_
  rw [voyage_thaw_rat _ _ hg, voyage_thaw_rat _ _ hg]

lemma VaryingPriceConvergence.rat (h : b.VaryingPriceConvergence v R σ) :
    b.VaryingPriceConvergence v (fun _ => ⊥) (fun _ => .id _) := by
  intro i X _ _ g hg s hs d
  refine (h i g (fun x j => (bot_le : ⊥ ≤ R i) (hg x j)) s hs d).congr fun j => ?_
  rw [voyage_thaw_rat _ _ hg, voyage_thaw_rat _ _ hg]

variable {X : Type} [Fintype X] [Nonempty X] {p q : Tile X}

lemma VaryingPriceConvergence.vol_tendsto (h : b.VaryingPriceConvergence v R σ) (i : ι) (hp : InMat (R i) p.gen.mat) :
    Tendsto (fun j => (voyage (σ ⟨i,j⟩) p).gen.vol (b.bell ⟨i,j⟩ (b.side i)))
      (b.inner i) (𝓝 (p.gen.coldVolume (v i) (b.side i) 0)) := by
  simpa only [Gen.thaw_zero] using! h i p.gen hp 0 (.zero _) ⟨0,fun _ _ _ => rfl⟩

lemma VaryingPriceConvergence.bid (h : b.VaryingPriceConvergence v R σ) (i : ι) (hp : InMat (R i) p.gen.mat)
    (hq : InMat (R i) q.gen.mat) (a : Bin p.gen.portLayout q.gen.portLayout) (s : ℝ) :
    Tendsto (fun j => bid (voyage (σ ⟨i,j⟩) p) (voyage (σ ⟨i,j⟩) q)
        a s (.arch (b.bell ⟨i,j⟩ (b.side i))))
      (b.inner i) (𝓝 (a.ice p q s (v i) (b.side i))) := by
  exact (h i _ (inMat_bin hp hq a) _ (a.isScore _ _ s)
    ⟨a.y,tag_at p q a s⟩).congr (fun j => by
    rw [voyage_thaw_bin]; rfl)

end

section
variable {v : Profile} {R : Subfield ℂ}

lemma Melts.full (h : b.Melts v R σ) : b.FullPriceConvergence (fun _ => v) (fun _ => R) σ := h

lemma Melts.rat (h : b.Melts v R σ) : b.Melts v ⊥ (fun _ => .id _) :=
  h.full.rat

lemma Melts.V (h : b.Melts v R σ) : b.VaryingPriceConvergence (fun _ => v) (fun _ => R) σ :=
  h.full.atSide _

lemma RealizesProfile.V (h : b.RealizesProfile v) : b.RealizesProfiles (fun _ => v) :=
  ⟨fun _ => h.tight,fun _ => h.conic,h.melts.V⟩

section
variable {X : Type} [Fintype X] [Nonempty X] {p q : Tile X}

lemma Melts.vol_tendsto (h : b.Melts v R σ) (i : ι) (hp : InMat R p.gen.mat) (d : Side) :
    Tendsto (fun j => (voyage (σ ⟨i,j⟩) p).gen.vol (b.bell ⟨i,j⟩ d))
      (b.inner i) (𝓝 (p.gen.coldVolume v d 0)) := by
  exact (h.full.atSide (fun _ => d)).vol_tendsto i hp

lemma Melts.bid (h : b.Melts v R σ) (i : ι) (hp : InMat R p.gen.mat)
    (hq : InMat R q.gen.mat) (a : Bin p.gen.portLayout q.gen.portLayout) (d : Side) (s : ℝ) :
    Tendsto (fun j => bid (voyage (σ ⟨i,j⟩) p) (voyage (σ ⟨i,j⟩) q)
        a s (.arch (b.bell ⟨i,j⟩ d)))
      (b.inner i) (𝓝 (a.ice p q s v d)) := by
  exact (h.full.atSide (fun _ => d)).bid i hp hq a s

lemma Melts.frost_shines (h : b.Melts v R σ) (hp : InMat R p.gen.mat) {f : ValuationType}
    (hs : Shines f p) (d : Side) :
    p.gen.coldVolume v d 0 + p.pay = 0 := by
  obtain ⟨i⟩ := Filter.nonempty_of_neBot (f := (m.U : Filter ι))
  refine tendsto_nhds_unique ((h.vol_tendsto i hp d).add_const _) (tendsto_const_nhds.congr fun j => ?_)
  exact ((hs (σ ⟨i,j⟩)).vol (.arch (b.bell ⟨i,j⟩ d)) (AsWide.arch _)).symm

end
end

variable {v : ι → Profile} {R : ι → Subfield ℂ}

open ShiftedLattice OAI.Analysis

variable (b)

lemma trim_inner {f : (Σ i, b.J i) → ℝ} {a : ι → ℝ}
    (h : ∀ i, Tendsto (fun j => f ⟨i,j⟩) (b.inner i) (𝓝 (a i))) :
    trim b.U f = trim b.U (fun p => a p.1) := by
  rw [← sub_eq_zero, ← trim_sub, ← map_zero (algebraMap ℝ (OAI.Analysis.RealGerm b.U)), trim_tendsto_iff]
  intro s hs
  refine b.eventually_iff.mpr (.of_forall fun i => ?_)
  exact (show Tendsto (fun j => f ⟨i,j⟩ - a i) _ (𝓝 0) from
    (sub_self (a i)) ▸ (h i).sub_const _).eventually hs

lemma trim_outer {a : ι → ℝ} {r : ℝ} :
    trim b.U (fun p => a p.1) = liftH r ↔ Tendsto a m.U (𝓝 r) := by
  change trim _ _ = algebraMap ℝ (OAI.Analysis.RealGerm b.U) r ↔ _
  rw [trim_tendsto_iff]
  refine ⟨fun h s hs => ?_, fun h => h.comp b.follows⟩
  have e : ∀ᶠ p : (Σ i, b.J i) in b.U, a p.1 ∈ s := h.eventually hs
  exact (b.eventually_iff.mp e).mono fun _ hi => hi.exists.choose_spec

variable [Hot] [PresentationLaws] {b} {X : Safe m} {x y : Track X}

lemma VaryingPriceConvergence.vol_showAt (h : b.VaryingPriceConvergence v R σ) (hx : ∀ i, InMat (R i) (x.tile i).gen.mat) :
    vol (b.showAt σ x) = trim b.U
      (fun p => (x.tile p.1).gen.coldVolume (v p.1) (b.side p.1) 0 + (x.tile p.1).pay) := by
  rw [showAt, Track.vol_lat]
  exact b.trim_inner (a := fun i => (x.tile i).gen.coldVolume (v i) (b.side i) 0 + (x.tile i).pay)
    fun i => (h.vol_tendsto i (hx i)).add_const _

lemma VaryingPriceConvergence.join_showAt (h : b.VaryingPriceConvergence v R σ) (hx : ∀ i, InMat (R i) (x.tile i).gen.mat)
    (hy : ∀ i, InMat (R i) (y.tile i).gen.mat) (a : Booth x y)
    {s : ι → ℝ} {r : ℝ} (hs : Tendsto s m.U (𝓝 r)) :
    vol (b.showAt σ x ⊔ shift (b.showAt σ y) (-r)) = trim b.U
      (fun p => a.ice (v p.1) p.1 (b.side p.1) (s p.1)) := by
  let u : Booth (b.send σ x) (b.send σ y) :=
    ⟨fun p => a.bin p.1,(a.play b.screen).rad,(a.play b.screen).sites⟩
  rw [showAt, showAt, u.vol_bid b.C (hs.comp b.follows)]
  refine b.trim_inner (a := fun i => a.ice (v i) i (b.side i) (s i))
    (fun i => ?_)
  exact h.bid i (hx i) (hy i) (a.bin i) (s i)

lemma VaryingPriceConvergence.call_showAt (h : b.VaryingPriceConvergence v R σ) (hx : ∀ i, InMat (R i) (x.tile i).gen.mat)
    (hy : ∀ i, InMat (R i) (y.tile i).gen.mat) (a : Booth x y)
    (hz : vol (b.showAt σ x) = 0)
    {s : ι → ℝ} {r : ℝ} (hs : Tendsto s m.U (𝓝 r)) :
    call (b.showAt σ x) (b.showAt σ y) r = trim b.U
      (fun p => a.ice (v p.1) p.1 (b.side p.1) (s p.1)) := by
  rw [call, ← gap_shift _ _ (-r), shift_shift, add_neg_cancel, shift_zero,
    gap, hz, sub_zero, sup_comm]
  exact h.join_showAt hx hy a hs

lemma RealizesProfiles.vol_show (h : b.RealizesProfiles v) (hx : ∀ i, InMat ⊥ (x.tile i).gen.mat) :
    vol (b.showCold x) = trim b.U
      (fun p => (x.tile p.1).gen.coldVolume (v p.1) (b.side p.1) 0 + (x.tile p.1).pay) :=
  h.melts.vol_showAt hx

lemma RealizesProfiles.call_show (h : b.RealizesProfiles v) (hx : ∀ i, InMat ⊥ (x.tile i).gen.mat)
    (hy : ∀ i, InMat ⊥ (y.tile i).gen.mat) (a : Booth x y)
    (hz : vol (b.showCold x) = 0)
    {s : ι → ℝ} {r : ℝ} (hs : Tendsto s m.U (𝓝 r)) :
    call (b.showCold x) (b.showCold y) r = trim b.U
      (fun p => a.ice (v p.1) p.1 (b.side p.1) (s p.1)) :=
  h.melts.call_showAt hx hy a hz hs

lemma RealizesProfiles.call_lit (h : b.RealizesProfiles v) (hx : x.NormalizedTrack) (hy : y.NormalizedTrack) (a : Booth x y)
    {s : ι → ℝ} {r : ℝ} (hs : Tendsto s m.U (𝓝 r)) :
    call (b.showCold x) (b.showCold y) r = trim b.U
      (fun p => a.ice (v p.1) p.1 (b.side p.1) (s p.1)) :=
  h.call_show (fun i => (hx i).rat) (fun i => (hy i).rat) a (hx.vol_showOn b.screen) hs

end ColdModel

lemma Pairing.V {ι : Type} {C : PriceSystem ι} {b v} (h : Pairing C b v) :
    PairingV C b (fun _ => v) :=
  ⟨h.toRealizesProfile.V,h.side,h.skirt,h.armed⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
