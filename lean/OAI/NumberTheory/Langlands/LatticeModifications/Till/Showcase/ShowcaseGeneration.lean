module

public import OAI.NumberTheory.Langlands.LatticeModifications.Till.Showcase
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Generate
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps
import OAI.NumberTheory.Langlands.Price.Compare

/-!
# Generation of the showcase
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Till.Showcase

open CategoryTheory Limits DG Collapse Lab

variable {σ : Type} {L : Lab σ} {d : Direction L} {M : Lab d.desk.ι}
    {T : Till d} {V : Venue M} {F : V.C ⟶ T.home.C}
    {dim} (h : T.Showcase V F) (t : T.Ready dim)
    (m : d.desk.E → Mark V.C) (b : ∀ e, (m e).BacksMap (T.mark e) F)

private abbrev lift (b : ∀ e, (m e).BacksMap (T.mark e) F) :
    Lift V.C.triCat t.law.action where
  toRawAction := Mark.raw m
  F := F.h
  exact_F := F.exact
  comp := b

variable [Price.InitialAPI]
include h

private theorem plenty : (lift t m b).Plenty := by
  intro r δ hδ
  obtain ⟨y,hy⟩ := M.exists_pos
  let s := δ / (4 * dim + 1)
  have hs : 0 < s := by unfold s; positivity
  have hy' : d.cone.Pos y := by
    have hw : ic y ∈ M.tube := by simpa [mem_tube]
    simpa [mem_tube] using h.includeTube hw
  obtain ⟨k,hk,w⟩ := compact_fits (L := d.cone)
    ((r.map d.desk.v).finite_toSet.isCompact)
    (isCompact_singleton (x := y)) (by simpa)
  let z := ic (s⁻¹ • k • y)
  have hz : z ∈ M.tube := by
    rw [mem_tube, im_ic]
    exact (hy.smul hk).smul (inv_pos.mpr hs)
  have hz' := h.includeTube hz
  refine ⟨⟨_, _, (h.leg (M.tube_subset_ctube hz)).display
    h.staffed.bench t.bench hz hz' F.exact⟩, fun e he => ?_⟩
  have fits : d.cone.Fits (d.desk.v e) (s • im z) := by
    rw [im_ic, smul_inv_smul₀ hs.ne']
    exact w _ (List.mem_map_of_mem he) _ rfl
  have bound : 4 * dim * s ≤ δ := by
    have : s * (4 * (dim:ℝ) + 1) = δ := div_mul_cancel₀ _ (by positivity)
    linarith
  apply Lift.Lens.toll_of_target
  exact (((t.moves e).strict t.bench hz' hs fits).mono bound).low

include t

theorem by_pieces {s : d.desk.Script} (hs : d.desk.Sound s)
    (P : V.C.Obj → Prop) (zero : ∀ X, IsZero X → P X)
    (step : ∀ ⦃X Y Z⦄, P X → P Z → V.C.triCat.ext X Y Z → P Y)
    (piece : ∀ e a, (e,a) ∈ s → ∀ n : ℕ, 0 < n →
      ∃ m, Mark.BacksMap m (T.mark (n • e)) F ∧ ∀ X, m.arrow X = 0 → P X)
    (X) : P X := by
  have avail (e) : ∃ m, Mark.BacksMap m (T.mark e) F ∧
      ((∃ f a, (f,a) ∈ s ∧ ∃ n : ℕ, 0 < n ∧ n • f = e) → ∀ X, m.arrow X = 0 → P X) := by
    by_cases i : ∃ f a, (f,a) ∈ s ∧ ∃ n : ℕ, 0 < n ∧ n • f = e
    · obtain ⟨f,a,w,n,hn,rfl⟩ := i
      obtain ⟨m,b,c⟩ := piece _ _ w n hn
      exact ⟨m,b,fun _ => c⟩
    · obtain ⟨m,b⟩ := h.pool e
      exact ⟨m,b,fun j => (i j).elim⟩
  choose m b g using avail
  have u := plenty h t m b
  have top : (lift t m b).Supported d.desk.top X := t.top _
  have claim (r : List d.desk.E) (hr : r ⊆ s.map Prod.fst) :
      Joint (lift t m b).Supported [r.sum] ≤ P := by
    induction r with
    | nil =>
      intro Y hy
      exact zero _ (u.law.zero hy.1)
    | cons e r ih =>
      rw [List.sum_cons]
      refine u.gen_split P step ?_ (ih (fun _ h => hr (.tail _ h)))
      obtain ⟨⟨_,a⟩,ha,rfl⟩ := List.mem_map.mp (hr List.mem_cons_self)
      rintro Y ⟨k,_⟩
      refine u.gen_actual P step ?_ Y k
      exact fun _ n hn => g _ ⟨_, a, ha, n, hn, rfl⟩ _
  exact claim _ (fun _ h => h) X ⟨top.mono hs.cover, trivial⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Till.Showcase
