module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena.Offset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import OAI.NumberTheory.Langlands.Layout.Align
import OAI.NumberTheory.Langlands.Split.SplitLength

/-!
# Starting incidence scene in swept columns

Prove alignment of low layouts with their sweeps. Thus at the initial object
we can shift each high layout and the corresponding edge layouts, independently
for different critical families, retaining all the incidence.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena

open scoped Ac
open BiproData

variable {C : Ac} [Abel C]

open Classical

section

variable {A B : C} {ι κ : Type} [Fintype ι] {ℓ : Length C ℝ}

/-- Accounting criterion. `R` is our chosen blockwise relation.
Its length must not exceed arena length by much, and the intersection
with the required relation must cover most of the arena via the original layout. -/
private theorem criterion {δ : ℝ} (L : Layout A κ) (r : RelA A A)
    (hL : L.defect ℓ ≤ δ) (hr : r.defect ℓ ≤ 4 * δ)
    (R : RelA L.obj L.obj) (hb : R.Blockwise L.split L.split)
    (hu : ℓ.sb R.sb ≤ ℓ A + δ)
    (hl : ℓ A - ℓ.sb
      (L.pack.push (R ⊓ ((L.post r).pack ≫ᵣ L.pack.flip)).dom) ≤ δ) :
    (L.post r).Aligns ℓ L (40 * δ) := by
  have hpos := le_trans (L.defect_nonneg ℓ) hL
  let U : RelA L.obj L.obj := ((L.pack ≫ᵣ r) ≫ᵣ L.pack.flip)
  change ℓ A - ℓ.sb (L.pack.push (R ⊓ U).dom) ≤ δ at hl
  have hp : (L.post r).defect ℓ ≤ 5 * δ := by
    linarith [L.defect_post ℓ r]
  unfold Layout.defect at hL
  have hd : U.defect ℓ ≤ 6 * δ := by
    refine (RelA.defect_seq ℓ _ _).trans ?_
    rw [RelA.defect_flip]
    linarith [RelA.defect_seq ℓ L.pack r]
  have hdist : R.dist₁ ℓ U ≤ 12 * δ := by
    rw [RelA.dist₁_eq, U.len_eq_dom, (R ⊓ U).len_eq_dom]
    linarith [abs_le.mp (L.pack.push_change ℓ (R ⊓ U).dom),
      ℓ.sb_nonneg (R ⊓ U).mulVal, U.mulVal_le_defect ℓ, ℓ.sb_le U.dom,
      abs_le.mp (L.pack.variation_le_defect ℓ)]
  refine Layout.Aligns.of_close R hb ?_ ?_
  · exact (R.defect_le ℓ U).trans (by linarith)
  · have hm : max ((L.post r).defect ℓ) (L.defect ℓ) ≤ 5 * δ :=
      max_le hp (hL.trans (by linarith))
    exact (add_le_add hdist hm).trans (by linarith)

private theorem trim_aux (S : Split A ι) (L : Layout A κ)
    (Y : ι → Sb L.obj) (δ : ℝ)
    (h : (∑ i, (L.defect ℓ + ℓ.sbDist (L.pack.push (Y i)) (S.block i))) ≤ δ) :
    (∑ i, ℓ.sb (Y i)) ≤ ℓ A + δ ∧
      (ℓ.Spans (fun i => L.pack.push (Y i) ⊓ S.block i) δ) := by
  constructor
  · refine le_trans ?_ (add_le_add (S.len_eq ℓ).symm.le h)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold Layout.defect
    linarith [abs_le.mp (L.pack.push_change ℓ (Y i)),
      ℓ.sub_le_sbDist (L.pack.push (Y i)) (S.block i)]
  · intro T ht
    have hv : S.mix (fun i => L.pack.push (Y i)) ≤ T := (S.mix_le_iff _).mpr ht
    refine (sub_le_sub_left (ℓ.sb_mono hv) _).trans (le_trans ?_ h)
    rw [S.len_mix, S.len_eq ℓ, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ =>
      le_add_of_nonneg_of_le (L.defect_nonneg ℓ)
        (sub_le_sub_right (ℓ.sb_mono le_sup_right) _)

omit [Fintype ι] in
private theorem sum_le (ℓ : Length C ℝ) (u : Finset ι) (T : ι → Sb A) :
    ℓ.sb (u.sup T) ≤ ∑ i ∈ u, ℓ.sb (T i) := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (ℓ.sb_sup_le ..).trans (add_le_add le_rfl ih)

private theorem lift_stable {S : Split A κ} {T : Split B κ} {f g : Mor A B}
    (hf : f.Blockwise S T) (hg : g.Blockwise S T) {U : Sb A} (hu : S.Stable U) :
    (T.prod T).Stable ((bip.lift f g).push U) := by
  rintro s _ ⟨x, hx, rfl⟩
  exact ⟨_, hu s hx, by simp [hf.apply, hg.apply]⟩

private theorem maps_pack {Z : ι → C} (P : On Z A)
    (L : ∀ i, Layout (Z i) κ) (i) :
    (L i).pack.Maps (P.assemble L).pack (bipro.incl (fun i => (L i).obj) i) (P.incl i) := by
  intro x y h
  exact ⟨_, RelA.maps_incl_pi (fun i => (L i).pack) i h,
    by rw [RelA.asRel_rel, ← Mor.seq_apply, P.incl_iso_inv]⟩

end

variable [Measured C] {b : Board} {p : Pace} {full : Zone} {tiny : ℝ} {A : C}

/-- Compare gaps pulled back to one input column. -/
private theorem column {κ : Type} {X : Win C} {I : Zone}
    (W : Wind p X) (L : Layout (I.atW X) κ) (trim : W.Trim I L)
    (P : Layout A κ) (q : Mor A A)
    (f : Fin p.N → Mor (I.atW X) A) (g : Fin p.N → Mor L.obj P.obj)
    (maps : ∀ j, L.pack.Maps P.pack (g j) (f j))
    (block : ∀ j, (g j).Blockwise L.split P.split)
    (j) (hq : f j ≫ₐ q = W.leg I f j) :
    ∃ D : Sb (bip P.obj P.obj), (P.split.prod P.split).Stable D ∧
      (len C).sb D ≤ len C (I.atW X) + p.γ * len C (I.atW X) ∧
      ∀ R : RelA P.obj P.obj, D ≤ R.sb →
        len C (I.atW X) -
          (len C).sb ((f j).pull (P.pack.push
            (R ⊓ ((P.post q.asRel).pack ≫ᵣ P.pack.flip)).dom)) ≤
          p.γ * len C (I.atW X) := by
  obtain ⟨Y, stable, budget⟩ := trim
  obtain ⟨small, spans⟩ := trim_aux (W.split I) L Y _ budget
  let diag (a) := bip.lift (g j) (W.send g j a)
  let term (a) := (diag a).push (Y a)
  refine ⟨Finset.univ.sup term, Split.Stable.finset_sup ?_, ?_, ?_⟩
  · intro a _
    refine lift_stable (block j) ?_ (stable a)
    unfold Wind.send
    split
    · exact block _
    · intro; simp
  · exact (sum_le _ _ _).trans (le_trans (Finset.sum_le_sum
      (fun a _ => (len C).sb_push_le (diag a) (Y a))) small)
  · intro R hR
    apply spans
    rintro a y ⟨⟨x, hx, hxy⟩, hy⟩
    refine ⟨g j x, ⟨W.send g j a x, ?_⟩, maps j hxy⟩
    constructor
    · rw [← RelA.pair_mem_sb]
      apply hR
      have hle := Finset.le_sup (f := term) (Finset.mem_univ a)
      exact hle ⟨x, hx, bip.lift_apply ..⟩
    · refine ⟨W.send f j a y, ⟨_, maps j hxy, ?_⟩, ?_⟩
      · rw [RelA.asRel_rel, ← Mor.seq_apply, hq, W.leg_apply _ _ hy]
      · simp only [RelA.flip_rel, Wind.send]
        split
        · exact maps _ hxy
        · simp

variable {α : Type} [Fintype α] {X : α → Win C}
variable (s : ∀ a, Sail b p full tiny (X a))
variable (P : On (fun c : α × Fin p.N => full.atW (X c.1)) A)

def low (l : b.Low) : Layout A (b.L l) :=
  P.assemble (fun c => (s c.1).start.low l)

private theorem sweep_defect (h) :
    (sweep s (fun _ => full) P h).asRel.defect (len C) ≤ 4 * (p.γ * len C A) := by
  rw [RelA.defect_eq, RelA.rank_asRel]
  linarith [sweep_gap s (fun _ => full) P h]

private theorem low_defect (l) :
    (low s P l).defect (len C) ≤ p.γ * len C A := by
  rw [low, P.defect_assemble, P.length_eq (len C), Finset.mul_sum]
  exact Finset.sum_le_sum (fun c _ => (s c.1).start.defect_low l)

private theorem low_alignment (l h) :
    ((low s P l).post (sweep s (fun _ => full) P h).asRel).Aligns
      (len C) (low s P l) (40 * (p.γ * len C A)) := by
  let M (c : α × Fin p.N) := (s c.1).start.low l
  let g c := bipro.incl (fun c => (M c).obj) c
  choose D hb hu hl using fun c : α × Fin p.N =>
    column ((s c.1).wind h) _ ((s c.1).trim h l) (low s P l) _
      (fun k => P.incl (c.1, k)) (fun k => g (c.1, k))
      (fun k => maps_pack P M (c.1, k))
      (fun k => bipro.blockwise_incl_pi (fun c => (M c).split) _) c.2
      (incl_sweep s (fun _ => full) P h _ _)
  let R := RelA.ofSb (Finset.univ.sup D)
  have hR : R.sb = Finset.univ.sup D := RelA.sb_ofSb _
  refine criterion _ _ (low_defect ..) (sweep_defect ..) R ?_ ?_ ?_
  · rw [← RelA.stable_sb_iff, hR]
    exact Split.Stable.finset_sup (fun c _ => hb c)
  · rw [hR, P.length_eq (len C), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact (sum_le _ _ _).trans (Finset.sum_le_sum (fun c _ => hu c))
  · exact P.codim_le_mul _ (fun c =>
      hl c R ((Finset.le_sup (f := D) (Finset.mem_univ c)).trans_eq hR.symm))

/-- Starting scene after sweeping. -/
theorem launch (ε : ℝ) (budget : 1000 * p.γ * len C A ≤ ε) :
    ∃ D : Scene (len C) A b ε, D.low = low s P ∧
      Flying s (fun _ => full) P D.toHighs 5 := by
  let sweep' (h) := (sweep s (fun _ => full) P h).asRel
  let H (h) := P.assemble (fun c => (s c.1).start.high h)
  let E (l h) := P.assemble (fun c => (s c.1).start.edge l h)
  have dh (h) : ((H h).post (sweep' h)).defect (len C) ≤ 5 * p.γ * len C A := by
    have dh : (H h).defect (len C) ≤ p.γ * len C A := by
      unfold H
      rw [P.defect_assemble, P.length_eq (len C), Finset.mul_sum]
      exact Finset.sum_le_sum (fun c _ => (s c.1).start.defect h)
    exact ((H h).defect_post ..).trans ((add_le_add dh (sweep_defect ..)).trans_eq (by ring))
  have hnn := mul_nonneg p.nonneg ((len C).nonneg A)
  refine ⟨⟨⟨fun h => (H h).post (sweep' h), fun h => (dh h).trans (by linarith)⟩,
    low s P, fun l => (low_defect s P l).trans (by linarith),
    fun l h => (E l h).post (sweep' h), ?_, ?_, ?_⟩, rfl, dh, ?_⟩
  · intro l h
    have de : (E l h).defect (len C) ≤ p.γ * len C A := by
      unfold E
      rw [P.defect_assemble, P.length_eq (len C), Finset.mul_sum]
      exact Finset.sum_le_sum (fun c _ => (s c.1).start.defect_edge l h)
    exact ((E l h).defect_post ..).trans ((add_le_add de (sweep_defect ..)).trans (by linarith))
  · intro l h
    have ref : (E l h).Refines (len C) (low s P l) (fun v => v.1.1) (p.γ * len C A) := by
      rw [P.length_eq (len C), Finset.mul_sum]
      exact Layout.Refines.assemble P (fun c => (s c.1).start.left l h)
    exact ((ref.post (sweep' h)).aligns.trans (low_alignment s P l h)).mono (by linarith)
  · intro l h
    have ref : (E l h).Refines (len C) (H h) (fun v => v.1.2) (p.γ * len C A) := by
      rw [P.length_eq (len C), Finset.mul_sum]
      exact Layout.Refines.assemble P (fun c => (s c.1).start.right l h)
    exact (ref.post (sweep' h)).mono (by linarith)
  · intro h a j v
    change _ ≤ ((H h).post (sweep' h)).image v
    unfold H sweep'
    rw [Layout.image_post, RelA.asRel_push, P.image_assemble,
      ← incl_sweep s (fun _ => full) P h a j, Mor.seq_push]
    exact Mor.push_mono _ ((Mor.push_mono _ ((s a).slot_start h v)).trans
      (P.incl_le_collect (fun c => ((s c.1).start.high h).image v) (a, j)))

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena
