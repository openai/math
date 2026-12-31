module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster.Timbre
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tally
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.FineUndo

/-!
# Integrating heard palettes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster
open AG Space Mint Filter Set Setting Plaques

variable {R : Roster} {S : Shape R} {N : Ordnance S} {a b : ℕ}

namespace Year

open Topology.Langlands

abbrev Key (q : Year N a) (V : Subgroup R.JAll) (c : Set N.D.D) :=
  V ≤ q.lock ∧ N.D.plaques.Coin V (R.border a) c

lemma patrol (q : Year N a) : Patrol q.lock (R.border a) := by
  refine ⟨R.keystone_border .., ?_⟩
  intro i hi j hj k hk
  have f := R.inv_border a (R.mul_border a (q.lock.inv_mem hk) (R.inv_border a (R.mul_border a hi hj)))
  rwa [mul_inv_rev, inv_inv, inv_inv] at f

lemma key_flood [R.Valid] {q : Year N a} {V : Subgroup R.JAll} {c : Set N.D.D}
    (h : q.Key V c) : q.Fine (flood q.lock c) :=
  h.2.pay q.patrol q.co h.1

private lemma border : OnPitchZero (R.border a) := fun _ p i => (p i).2

lemma after [R.Valid] [Lit N] (q : Year N a) : AfterFine N.D q.Key :=
  ⟨inferInstance, Lit.pose,
    _, q.co.mem_nhds, _, R.compact_border a, border, fun _ _ e _ h => ⟨e,h⟩⟩

variable [ReelBase R]

abbrev Score (N : Ordnance S) (i : R.I) := N.D.plaques.simple →ₗ[ℂ] Ledger N i

variable (q : Year N a) (i : R.I) (δ : ℤ) (w : (q.node i Unit).K)

open Classical in
def note : Score N i :=
  epsilon fun L => PartReceipt q.lock (R.border a) R.Haar
    (fun z c => q.spot i (Dye.one δ c) z w) L

def song : Score N i := ∑ k ∈ R.band a, q.note i k w

variable [R.Valid] [Lit N] [ScanAPI R] [Subsingleton R.I] [Lamp.GlowAPI R]
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] [EAPI R.k] [Piezo R.k]
    [ReelLegend R] [ReelLegible R] [CrownAPI S] [ReelWarm R]

lemma note_bit {V} (co : IsCO V) {c} (k : q.Key V c) :
    q.note i δ w (N.D.plaques.bit k.2.small) =
      (R.Haar.real V : ℂ) • q.beat i δ (flood q.lock c) w := by
  have stretch : N.D.plaques.Stretch q.lock (R.border a) :=
    fun _ z a m t => q.after.step _ z a m (fun _ co _ hc _ => t _ co hc.1 _ hc.2)
  obtain ⟨_,_,g⟩ := part_receipt (season N i) R.Haar q.co q.patrol
    (Lit.pose (N:=N) _ q.co _ (R.compact_border _) border) stretch
  let f z c := q.spot i (Dye.one δ c) z w
  have e : N.D.plaques.PartAdd q.lock (R.border a) (season N i) f := by
    intro d e h k u p
    let l := season N i
    exact Germ.coe_eq.mp (show ((fun z => f z (d ∪ e)) : Germ l ℂ) =
      ((fun z => f z d + f z e) : Germ l ℂ) from beat_add w δ h k u p)
  obtain ⟨L,p,-⟩ := g _ e
  exact (show PartReceipt q.lock (R.border a) R.Haar f (q.note i δ w) from
    Classical.epsilon_spec ⟨_,p⟩) _ co k.1 c k.2

lemma song_bit {V} (co : IsCO V) {c} (k : q.Key V c)
    {s} (le : R.band a ⊆ s) :
    q.song i w (N.D.plaques.bit k.2.small) =
      (R.Haar.real V : ℂ) • ∑ δ ∈ s, q.beat i δ (flood q.lock c) w := by
  rw [song, LinearMap.sum_apply]
  simp_rw [q.note_bit i _ w co k]
  rw [← Finset.smul_sum]
  exact congrArg (_ • ·) (Finset.sum_subset le fun _ _ => beat_blank w _ (key_flood k))

lemma note_blank (h : δ ∉ R.band a) : q.note i δ w = 0 := by
  refine q.after.step_ext (fun V co c k _ => ?_)
  rw [q.note_bit i δ w co k, beat_blank w _ (key_flood k) h,smul_zero]
  rfl

lemma song_sum (s) (le : R.band a ⊆ s) (z) :
    q.song i w z = ∑ δ ∈ s, q.note i δ w z := by
  rw [song, LinearMap.sum_apply]
  exact Finset.sum_subset le (fun _ _ h => by rw [q.note_blank i _ w h]; rfl)

lemma song_add (v) :
    q.song i (v+w) = q.song i v + q.song i w := by
  refine q.after.step_ext (fun V co c k _ => ?_)
  simp only [LinearMap.add_apply, q.song_bit i _ co k (subset_refl _),
    map_add, Finset.sum_add_distrib, smul_add]

lemma song_congr (v) (h : EO.charge v = EO.charge w) :
    q.song i v = q.song i w := by
  refine q.after.step_ext (fun V co c k _ => ?_)
  simp only [q.song_bit i _ co k (subset_refl _)]
  exact congrArg (_ • ·) (Finset.sum_congr rfl fun _ _ =>
    hear_congr (Dye.ok_one _ (key_flood k)) h)

open WT

lemma song_step {t : Year N a} (le : q ≤ t) :
    q.song i w = t.song i ((step le i Unit).kPull w) := by
  refine t.after.step_ext (fun V co c k _ => ?_)
  have j : q.Key V c := ⟨k.1.trans (lock_le le),k.2⟩
  rw [q.song_bit i _ co j (subset_refl _), t.song_bit i _ co k (subset_refl _)]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun δ _ => ?_)
  exact hear_step Lit.body le (Dye.ok_one _ (key_flood j)) (Dye.ok_one _ (key_flood k))
    (by simpa only [add_zero] using reads_flood δ 0 (lock_le le) c) w

variable (t : Year N b) (j : R.JAll) (le : oldLevel j t.lock ≤ q.lock)
    (g : q.yes.Letter t.yes i j (α := Unit) some)
include le

private lemma hop :
    (q.note i δ w).comp (N.D.plaques.coinsRep j⁻¹) =
      t.note i (δ + R.pitch (j i)) (g.map.kPull w) := by
  have after : AfterFine N.D (fun V c => t.Key V c ∧ q.Key (oldLevel j V) (undo N.D j c)) :=
    ⟨inferInstance, Lit.pose, t.after.event.and ((tendsto_retreat j).eventually q.after.event)⟩
  refine after.step_ext ?_
  rintro V co c ⟨k,h⟩ _
  rw [LinearMap.comp_apply,coinsRep_bit,t.note_bit i _ _ co k]
  erw [q.note_bit i _ _ (oldLevel_co j co) h, oldLevel_vol]
  refine congrArg (_ • ·) ?_
  have r := Lamp.GlowAPI.echo
    (show q.yes.Echoes t.yes i j some g.leg from fun _ _ => g.link)
    (Dye.ok_one _ (key_flood h)).clear (Dye.ok_one _ (key_flood k)).clear
    (reads_undo δ j (R.pitch (j i)) le c)
  exact hear_pull Lit.body (Dye.ok_one _ (key_flood k)) g.leg r g.sub w

lemma song_letter (z) :
    t.song i (g.map.kPull w) (N.D.plaques.coinsRep j z) = q.song i w z := by
  let p := R.pitch (j i)
  let s := R.band a ∪ (R.band b).image (· - p)
  have u : R.band b ⊆ s.image (· + p) := fun δ h =>
    Finset.mem_image.mpr
      ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), sub_add_cancel δ p⟩
  rw [q.song_sum i w s Finset.subset_union_left, t.song_sum i _ _ u,
    Finset.sum_image (add_left_injective p).injOn]
  refine Finset.sum_congr rfl fun δ _ => ?_
  change t.note i (δ + R.pitch (j i)) _ _ = _
  rw [← hop q i δ w t j le g, LinearMap.comp_apply, ← Module.End.mul_apply,
    ← map_mul, inv_mul_cancel, map_one]
  rfl

end Year
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster
