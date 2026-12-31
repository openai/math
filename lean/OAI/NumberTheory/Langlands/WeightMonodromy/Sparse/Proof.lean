module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.API
public import OAI.NumberTheory.Langlands.WeightMonodromy.PackLaw
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.API

import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill.Keep
import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill.Carve
import OAI.NumberTheory.Langlands.Represent
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.BalanceBasic

/-!
# Sparse incidence

Assembly. The square on the board gives the existence of low layouts.
To stitch despite bans, represent the kept edges by a layout. The square
itself gives all support conditions needed for refinement.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sparse

open Restr Incidence

namespace Drill.Valid

variable {d : Drill} (hd : d.Valid)
include hd

private theorem slot_small : d.slot.defect d.ℓ ≤ d.H / d.T := by
  refine hd.δ_le.trans (hd.error_purse.trans ?_)
  linarith only [hd.purse_nonneg, hd.purse_small]

private theorem low_exists (g) : ∃ L, d.License g L := by
  classical
  obtain ⟨_, hg⟩ := hd.grown g
  obtain ⟨L, h⟩ := (hg.left.reindex (d.lowEquiv g).symm).exists_layout
  refine ⟨L, ?_, ?_⟩
  · convert h.represents using 1
    ext1 a
    simp only [Function.comp_apply, d.V_eq, Equiv.apply_symm_apply]
  · apply h.defect.trans
    rw [hd.ok.width]
    change _ ≤ d.purse
    linarith only [hd.error_small, hd.error_nonneg]

private theorem stitch {g L} (hL : d.License g L)
    {κ : Type} {tag : d.Q.Vert → κ} (hp : Groups d.h d.Q tag)
    (ban : Finset Nat.Primes) :
    L.Stitch d.ℓ (d.slot.map tag)
      (fun a j => ∃ i, tag i = j ∧ Link d.bad ban d.h d.Q a i)
      (fee d.T d.H d.K₀ ban) := by
  classical
  obtain ⟨q, rfl⟩ := d.groups_factor hp
  obtain ⟨E, hg⟩ := hd.grown g
  obtain ⟨N, hr⟩ := (hd.balanced_kept hg ban).exists_layout
  have hn := hr.defect
  rw [d.fee_eq]
  have h₁ := hd.error_purse
  have h₂ := hd.purse_small
  have h₃ := hd.loss_nonneg ban
  have h₄ := hd.purse_nonneg
  refine ⟨_, inferInstance, (fun k => d.lowEquiv g k.val.1), (q ∘ fun k => k.val.2),
    N, (fun k => hd.permit_link rfl k.property), ?_, ?_, ?_⟩
  · linarith only [hn, h₁, h₂, h₃, h₄]
  · refine hr.supported.refines hL.represents (fun k =>
      (hg.le_left _ _).trans_eq (d.V_eq _ _)) ?_
    linarith only [hn, h₁, h₂, h₃, h₄, hd.license_defect hL]
  · suffices ha : (N.map (fun k => k.val.2)).Aligns d.ℓ (d.slot.map d.proj)
        (d.H / d.T + 5000 * d.loss ban) from ha.map q
    refine hg.right.aligns (hr.supported.map _ (fun k => hg.le_right _ _))
      (hd.slot_supported.map d.proj (fun _ => le_rfl)) ?_
    rw [Layout.defect_map, Layout.defect_map]
    have hs : d.slot.defect d.ℓ ≤ d.error := hd.δ_le
    linarith only [hn, h₁, h₂, h₃, h₄, hs]

private theorem works :
    Works d.r d.D d.bad d.v d.T d.M d.h₀ d.h d.z d.Q where
  slot_defect := hd.slot_small
  low := hd.low_exists
  stitch hL := hd.stitch hL
  age hL := hd.carve_age hL
  cells hL := hd.carve_cells hL

end Drill.Valid

public theorem of_incidence [PackingAPI] (inc : IncidenceTheorem) : Theorem := by
  obtain ⟨c, hc⟩ := inc
  refine ⟨max c (2 ^ 100), le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro K F r T hT bad hr C _ _ D hD b hb hbt v hw
    K₀ K₁ h₀ h hl hlog z hz M hs ι _ Q f k hQ hf hbnd hsat
  obtain ⟨hT₁, hT₂⟩ := max_le_iff.mp hT
  have hready : Ready c b r bad (scale T z.H) :=
    ⟨hr.request, hs.valid hT₂, hT₁, hbt, hr.anchor, hr.primes,
      hr.unram, hr.bad_anchor, hr.bad_card⟩
  let d : Drill := { K, F, r, C, D, v, T, M, bad, K₀, K₁, h₀, h, z, ι, Q }
  have hd : d.Valid :=
    ⟨hD, hc hready hD hb h hlog, hz,
      (PackingAPI.packsAll (hD.sheetBase hw) hz).packs hQ (r.base_le_top v),
      hr, hQ.good, hf, hs, hsat, hbnd, hT₂, hl⟩
  exact hd.works

end OAI.NumberTheory.Langlands.WeightMonodromy.Sparse
