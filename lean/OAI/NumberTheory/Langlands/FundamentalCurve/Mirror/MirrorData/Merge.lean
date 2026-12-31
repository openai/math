module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SurfaceAPI
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData.Bonus
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData.Doubling
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData.Inequality
import OAI.NumberTheory.Langlands.Degree.CompatBounds
import OAI.NumberTheory.Langlands.Degree.CompatEnergy
import OAI.NumberTheory.Langlands.Degree.DegreeRefine
import OAI.NumberTheory.Langlands.FlagReadout
import OAI.NumberTheory.Langlands.FlagChain.FuelReadout
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.Lovasz
import OAI.NumberTheory.Langlands.LovaszMajorant
import OAI.NumberTheory.Langlands.Degree.LovaszUSC
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.ScoreDegree

/-!
# Parallelogram and compatibility from surface inequality
-/

/-!
## Twin charges

Two charges on X, slopes ±1, weights R/2. Combining the inequality
with the exact Lovász value on HN and rescaling gives an upper test
of the parallelogram half-sum by the Lovász sum with a penalty
away from X. Let R grow; use usc. Reverse by doubling.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData

open _root_.Filter Topology
open scoped NNReal

variable {T L K V : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable [AddCommGroup V] {M : MirrorData L V}


private theorem raw_win {D E : Degree L} (hD : D.hn.L2) (hE : E.hn.L2)
    (X : Score2 L) (c : ℝ)
    (w : ↑(c + dist X 0 ^ 2) ≤
      (E + X.degree).lovasz (D + X.degree).hn) :
    ∃ P : Score2 L, ↑(c + dist P X ^ 2) ≤ (D + E).lovasz P := by
  let P := D.prox X
  rw [← (D + X.degree).hn2_eq (D.tilt_l2 hD X)] at w
  change _ ≤ (E + X.degree).lovasz P at w
  rw [E.lovasz_add_l2 hE (Degree.pairing_degree_l2 X), Degree.lovasz_pairing] at w
  have l : ↑(c + dist X 0 ^ 2 - pairing X P) ≤ E.lovasz P := by
    rw [EReal.coe_sub, EReal.sub_le_iff_le_add (by simp) (by simp)]
    exact w
  have e : c + dist P X ^ 2 = (dist P 0 ^ 2 - pairing X P) +
      (c + dist X 0 ^ 2 - pairing X P) := by
    rw [dist_comm P X]; unfold pairing; ring
  refine ⟨P,?_⟩
  rw [e,EReal.coe_add,D.lovasz_add_l2 hD hE]
  exact add_le_add (D.lovasz_prox hD X).ge l

private theorem scale_dist (P Q : Score2 L) {R : ℝ} (h : 0 ≤ R) :
    dist (P.scale R) (Q.scale R) = R * dist P Q :=
  Score.d2_scale _ _ h

private theorem win {D E : Degree L} (hD : D.hn.L2) (hE : E.hn.L2)
    (X : Score2 L) (a e : ℝ)
    (w : ∀ R : ℝ, 0 < R → ↑(e + R*a + dist (X.scale R) 0 ^ 2) ≤
      (E + (X.scale R).degree).lovasz (D + (X.scale R).degree).hn) :
    a ≤ (D + E).lovasz X := by
  have h := D.hn_l2_add hD hE
  refine extract (p := X) (f := fun Y : Score2 L => (D+E).lovasz Y) e
    ((D + E).upperSemicontinuous_lovasz h X) dist_nonneg
    (fun Y => ((D + E).lovasz_le_pairing h Y).trans (EReal.coe_le_coe_iff.mpr
      (le_trans (le_abs_self _) (abs_pairing_le _ _)))) ?_
  intro R hr
  obtain ⟨P,hP⟩ := raw_win hD hE _ _ (w R hr)
  let Q := P.scale R⁻¹
  have hQ : Q.scale R = P := by
    apply Score2.toScore_injective
    simp [Q,Score.scale_scale _ (inv_nonneg.mpr hr.le) hr.le,hr.ne']
  have he : a + e/R + R * dist Q X ^ 2 =
      R⁻¹ * (e + R*a + dist P (X.scale R) ^ 2) := by
    rw [← hQ,scale_dist _ _ hr.le]
    field_simp; ring
  refine ⟨Q,?_⟩
  rw [he,EReal.coe_mul]
  unfold Q
  rw [Score2.toScore_scale, Degree.lovasz_scale _ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left hP (by positivity)

theorem Basic.quad (hb : M.Basic) (h : M.SurfaceLaw) : M.QuadLaw := by
  apply hb.quad_of_one_side
  intro x y u hp hm
  let X := Score2.ind u
  rw [← Degree.add_apply, ← Degree.lovasz_ind, ← Score2.toScore_ind]
  refine win (hb.bounded x).l2 (hb.bounded y).l2 X _ (M.e x y) ?_
  intro R hr
  let c : ℝ≥0 := ⟨R,hr.le⟩
  have w := h x y (fun _ => c/2) twinSlope (fun _ => u) (twin_finite x y u hp hm)
  rw [graphEuler_twin, rear_twin, tilted_twin, tilted_twin] at w
  have d : (X.scale R).degree = c • Degree.cut u := by
    change (X.toScore.scale c).degree = _
    rw [Score.degree_scale X.l2.l1]
    simp [X]
  have norm : dist X 0 ^ 2 = rk u := by
    rw [← pairing_self, Score2.pairing_eq]
    simp [X]
  have e : dist (X.scale R) 0 ^ 2 = R ^ 2 * rk u := by
    rw [← Score2.zero_scale R, scale_dist _ _ hr.le, mul_pow,norm]
  rw [e,d]
  exact w

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData

end
end

/-!
## Merging surface charges into compatibility

First with integer slopes. We want compatibility of D and E with
these charges. To test on flag steps, we add slope-zero charges
to D. Then we add arbitrary charges to E (directly, using
compatibility with pairing degrees). Finally we get all psd charges
by scaling the probe and approximating slopes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData

open _root_.Filter Topology
open scoped NNReal

variable {T L K V : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable [AddCommGroup V] {M : MirrorData L V}
variable {I J : Type} [Fintype I] [Fintype J]


open FlagChain

variable {D E : Degree L} {c : ℝ}

/-- Criterion: adding cut charges to D with finite cuts for E. -/
private theorem compat_of_cuts (hd : D.hn.L2) (he : E.hn.L2)
    (add : ∀ {J : Type} [Fintype J] (u : J → ℝ≥0) (G : J → L), (∀ j, E (G j) ≠ ⊥) →
      ↑(c + ∑ j, u j * (E (G j)).toReal) ≤
        E.lovasz (D + ∑ j, u j • Degree.cut (G j)).hn) :
    D.Compat E c := by
  apply Degree.compat_of_step hd he
  intro n C hc s hs
  let u (j : Fin (n+1)) := (jump s j).toNNReal
  let a := (u (Fin.last n) : ℝ) - jump s (Fin.last n)
  have shift (d : L → ℝ) (bot : d ⊥ = 0) :
      (∑ j, u j * d (C.cut j)) = C.readout d s + a * d ⊤ := by
    rw [← sub_eq_iff_eq_add',readout_jump,← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _)]
    · simp [a,sub_mul]
    · intro j _ ne
      by_cases b : j = 0
      · simp [b,bot]
      · simp [u,jump_nonneg hs.antitone b ne]
  have deg : (∑ j, u j • Degree.cut (C.cut j)) =
      (C.point s).degree + Degree.flat a := by
    ext x
    rw [Degree.sum_apply, Degree.add_apply, Score.degree_apply (C.point s).l2.l1,
      C.pair_point_ind hs.antitone,Degree.flat_apply,← EReal.coe_add]

    have e := shift (fun y => rk (x ⊓ y)) (by simp)
    simp only [inf_top_eq] at e
    rw [bonus,← e]
    simp only [Degree.smul_apply,Degree.cut_apply,← EReal.coe_mul]
    exact (map_sum (show ℝ →+ EReal from ⟨⟨_, EReal.coe_zero⟩, EReal.coe_add⟩)
      _ Finset.univ).symm
  have l := add u C.cut hc
  change (↑(c + ∑ j, u j * E.rawD (C.cut j)) : EReal) ≤ _ at l
  rw [shift _ (by simp [Degree.rawD]), E.rawD_top, deg, ← add_assoc D, Degree.hn_add_flat,
    ← (D + _).hn2_eq (D.tilt_l2 hd _), E.lovasz_addConst (E.admissible_of_l2 he (Score2.l2 _)),
    ← add_assoc, add_comm c] at l
  apply (EReal.addLECancellable_coe (a * E.total)).add_le_add_iff_right.mp
  rw [E.lovasz_point C hc hs.antitone,← EReal.coe_add,← EReal.coe_add]
  exact l

/-- Adding cut charges on the right. -/
private theorem compat_more (hd : D.hn.L2) (he : E.hn.L2) (h : D.Compat E c)
    (u : I → ℝ≥0) (F : I → L) (fin : ∀ i, D (F i) ≠ ⊥) :
    D.Compat (E + ∑ i, u i • Degree.cut (F i))
      (c + ∑ i, u i * (D (F i)).toReal) := by
  classical
  have aux (S : Finset I) :
      let B := E + ∑ i ∈ S, u i • Degree.cut (F i)
      B.hn.L2 ∧ D.Compat B (c + ∑ i ∈ S, u i * (D (F i)).toReal) := by
    induction S using Finset.induction with
    | empty => simpa using And.intro he h
    | @insert i S hi ih =>
      let X := Score2.ind (F i)
      have slope := Degree.pairing_degree_l2 X
      have pass := D.compat_pairing hd X (c := (D (F i)).toReal) (by simp [X,D.coe_of_ne_bot (fin i)])
      have e : X.degree = Degree.cut (F i) := by simp [X]
      rw [e] at slope pass
      dsimp only
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm (u i • _), add_comm ((u i : ℝ)*_),
        ← add_assoc, ← add_assoc]
      have v := Degree.hn_l2_smul _ slope (u i)
      exact ⟨Degree.hn_l2_add _ ih.1 v, ih.2.add_right (pass.smul_right _) ih.1 v⟩
  exact (aux Finset.univ).2

private theorem compat_limit {w : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 c))
    (h : ∀ᶠ n in atTop, D.Compat E (w n)) :
    D.Compat E c := by
  intro X
  have lim : Tendsto (fun n => E.lovasz X + ↑(w n)) atTop (𝓝 (E.lovasz X + ↑c)) :=
    (EReal.continuousAt_add (p := (E.lovasz X,↑c)) (by simp) (by simp)).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (EReal.tendsto_coe.mpr hw))
  exact le_of_tendsto lim (h.mono fun _ a => a X)

private theorem compat_div (p : ℝ≥0) (hp : p ≠ 0)
    (h : D.Compat (p • E) (p * c)) : D.Compat E c := by
  have v := h.smul_right p⁻¹
  rwa [← mul_smul, ← mul_assoc, ← NNReal.coe_mul, inv_mul_cancel₀ hp, one_smul,
    NNReal.coe_one, one_mul] at v

variable (hb : M.Basic) (hs : M.SurfaceLaw)

include hb hs

theorem graph_compat (x y : V) (s : I → ℝ≥0) (r : I → ℤ) (F : I → L)
    (fin : ∀ i, M.d (y + r i • x) (F i) ≠ ⊥) :
    (M.tilted x s F).Compat (M.tilted y (rear s r) F) (M.graphEuler x y s r F) := by
  apply compat_of_cuts (hb.bounded_tilted ..).l2 (hb.bounded_tilted ..).l2
  intro J _ u G h
  simp only [tilted_ne_bot] at h

  have w := hs x y (Sum.elim s u) (Sum.elim r 0) (Sum.elim F G)
    (by rintro (i|j); exact fin i; simpa using h j)
  rwa [graphEuler_extra _ _ _ _ _ _ _ _ h, tilted_extra, tilted_union] at w

private theorem compat_int (x y : V) (s t : I → ℝ≥0) (r : I → ℤ) (F : I → L)
    (reg : ∀ i, M.regular (F i)) (h : rear s r ≤ t) :
    (M.tilted x s F).Compat (M.tilted y t F)
      (M.tiltedEuler x y s t (fun i => -((s i : ℝ)*r i)) F) := by
  obtain ⟨u,rfl⟩ := exists_add_of_le h
  rw [tiltedEuler_add _ _ _ _ _ _ _ _ (fun i => reg i _),
    ← graphEuler_eq _ (hb.quad hs) _ _ _ _ _ reg, tilted_add]
  exact compat_more (hb.bounded_tilted ..).l2 (hb.bounded_tilted ..).l2
    (graph_compat hb hs _ _ _ _ _ (fun i => reg i _)) _ _ (by simp [reg _ _])

theorem Basic.compat : M.CompatLaw := by
  intro x y I _ s t h F reg hp
  obtain ⟨g,lim,w⟩ := offdiag_approx s t h hp
  apply compat_limit ((M.tiltedEuler_continuous x y s t F).continuousAt.tendsto.comp lim)
  filter_upwards [eventually_gt_atTop 0] with m hm
  obtain ⟨r,l,e⟩ := w m hm
  have v := compat_int hb hs x (m • y) s _ r F reg l
  rw [e,tiltedEuler_scale _ hb (hb.quad hs) _ _ _ _ _ _ reg _ hm,
    hb.tilted_scale _ _ _ _ hm] at v
  apply compat_div ((m : ℝ≥0)^2) (by positivity)
  rw [NNReal.coe_pow, NNReal.coe_natCast]
  exact v

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData

end
end
