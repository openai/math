module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Rep
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.RepBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Grain.Law.Saturation
import OAI.NumberTheory.Langlands.Win.WinLaw
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
Representability by grain of any sufficiently wide slab.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {A Y : Type} [Fintype A] {C : Ac} [Abel C] [Measured C]
  {P : Slabs C A} {s : Site A Y} {g : ∀ H, Grain Y (P.slab H)}
variable [Finite Y] [Nonempty Y]

namespace Store

variable (L : Store P s g) {w : ℝ} {J : Band Y}
  (hw : 0 ≤ w) (hJ : s.Fits J) {H : ℝ}
include L hw hJ

omit hJ [Finite Y] [Nonempty Y] in
theorem base : 0 ≤ w*s.L := mul_nonneg hw L.site.pos.le

private theorem sat (wide : w*s.L ≤ H) (a b) :
    (len C).sb (g H w J a b) = max (b-a) 0 * (s.n * mass w J) := by
  have hH := (L.base hw).trans wide
  rcases le_total a b with ab|ba
  · rw [max_eq_left (sub_nonneg.mpr ab)]
    exact (L.grain hH).exact L.site hw wide hJ ab
  rw [max_eq_right (sub_nonpos.mpr ba), zero_mul]
  exact ((len C).sb_le _).trans
    (Length.isZero _ ((L.sl.slab hH).toExact.isZero ba)).le
      |>.antisymm (Length.nonneg _ _)

variable {X : Win C}

private theorem emb_monic (wide : w*s.L ≤ H)
    (hx : Win.Law X (s.n * mass w J))
    (j : Mor X (P.slab H)) (hj : ∀ a b, (j.seg a b).range = g H w J a b) :
    j.Monic := by
  refine (Win.monic_iff _).mpr fun a b => Measured.faithful.monic_of_rk ?_
  rw [Length.rk, hj]
  exact (L.sat hw hJ wide a b).trans (hx.len_all a b).symm

private theorem seed (wide : w*s.L ≤ H) :
    ∃ (X : Win C) (j : Mor X (P.slab H)), Win.Law X (s.n * mass w J) ∧
      ∀ a b, (j.seg a b).range = g H w J a b := by
  have hH := (L.base hw).trans wide
  have z := (L.grain hH).isSub hw hJ
  have ran (a b) : (z.incl.seg a b).range = g H w J a b := Sb.range_incl _
  have m (a b) : (z.incl.seg a b).Monic := Sb.incl_monic _
  refine ⟨_, z.incl, Win.Law.of_monic_epic (L.sat hw hJ wide) ?_ ?_, ran⟩
  · intro a b c ab bc
    exact Mor.Monic.of_seq ((z.incl.seg_nat le_rfl bc).symm ▸
      (m a b).seq ((L.sl.slab hH).toExact.monic a bc))
  · intro a b c ab bc
    apply Mor.epic_iff_range.mpr
    apply (m b c).push_injective
    rw [← Mor.range_seq, z.incl.seg_nat ab le_rfl, Mor.push_top, Mor.range_seq,
      ran, ran, (L.grain hH).upper hw hJ ab bc]

/-- Given a seed at base width, lift it (or project it) to each width. -/
private theorem liftOne (hx : Win.Law X (s.n * mass w J)) (i : Mor X (P.slab (w*s.L)))
    (ri : ∀ a b, (i.seg a b).range = g (w*s.L) w J a b) (H : ℝ) :
    ∃ j : Mor X (P.slab H), 0 ≤ H →
      (∀ a b, (j.seg a b).range = g H w J a b) ∧
      (w*s.L ≤ H → j ≫ₐ P.pad H (w*s.L) = i) ∧
      (H ≤ w*s.L → i ≫ₐ P.pad (w*s.L) H = j) := by
  have b := L.base hw
  rcases le_or_gt H (w*s.L) with le|gt
  · refine ⟨_, fun hH => ⟨fun a b => ?_, fun ge => ?_, fun _ => rfl⟩⟩
    · rw [Mor.seg_seq, Mor.range_seq, ri, L.pad_range hH le hw hJ]
    · rw [le.antisymm ge, L.pad_self b, Mor.seq_aid, Mor.seq_aid]
  obtain ⟨X', k, hx', rk⟩ := L.seed hw hJ gt.le
  let p := k ≫ₐ P.pad H (w*s.L)
  have rp (a d) : (p.seg a d).range = g (w*s.L) w J a d := by
    rw [Mor.seg_seq, Mor.range_seq, rk, L.pad_range b gt.le hw hJ]
  have mi := L.emb_monic hw hJ le_rfl hx i ri
  have mp := L.emb_monic hw hJ le_rfl hx' p rp
  have eq : i.range = p.range := Sb.seg_ext fun a d => by
    rw [Sb.seg_range, Sb.seg_range, ri, rp]
  let e := mi.iso mp eq
  refine ⟨e.hom ≫ₐ k, fun _ => ⟨fun a d => ?_, fun _ => ?_, fun h => (gt.not_ge h).elim⟩⟩
  · rw [Mor.seg_seq, ((Win.epic_iff _).mp e.hom_epic a d).range_seq, rk]
  · rw [Mor.seq_assoc]
    exact mi.iso_hom mp eq

private theorem represents : ∃ X e, Rep s g w J X e := by
  obtain ⟨X, i, hx, ri⟩ := L.seed hw hJ le_rfl
  choose e eq using L.liftOne hw hJ hx i ri
  have b := L.base hw
  refine ⟨X, e, b, hx, fun hH => (eq _ hH).1, fun wide => ?_, ?_⟩
  · exact (Win.monic_iff _).mp
      (L.emb_monic hw hJ wide hx _ (eq _ (b.trans wide)).1)
  intro H K hK le
  have atK := eq K hK
  have atH := eq H (hK.trans le)
  rcases le_total H (w*s.L) with h|h
  · rw [← atH.2.2 h, Mor.seq_assoc, L.pad_trans hK le h, atK.2.2 (le.trans h)]
  rcases le_total K (w*s.L) with k|k
  · rw [← L.pad_trans hK k h, ← Mor.seq_assoc, atH.2.1 h, atK.2.2 k]
  -- target width also wide; test within its grain
  have m := L.emb_monic hw hJ le_rfl hx i ri
  rw [← atK.2.1 k] at m
  suffices aid X ≫ₐ e K = e H ≫ₐ P.pad H K by simpa using this.symm
  apply detect m
  · exact Sb.seg_le_iff.mpr fun a d => by
      rw [Sb.seg_range, Sb.seg_range, Mor.seg_seq, Mor.range_seq,
        atH.1, atK.1, L.pad_range hK le hw hJ]
  · rw [Mor.aid_seq, atK.2.1 k, Mor.seq_assoc, L.pad_trans b k le, atH.2.1 h]

omit hw hJ in
theorem emitter (w : ℝ) (J : Band Y) :
    ∃ X e, 0 ≤ w → s.Fits J → Rep s g w J X e := by
  by_cases ok : 0 ≤ w ∧ s.Fits J
  · obtain ⟨X, e, h⟩ := L.represents ok.1 ok.2
    exact ⟨X, e, fun _ _ => h⟩
  · exact ⟨0, fun _ => 0, fun a b => (ok ⟨a,b⟩).elim⟩

end Store
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
