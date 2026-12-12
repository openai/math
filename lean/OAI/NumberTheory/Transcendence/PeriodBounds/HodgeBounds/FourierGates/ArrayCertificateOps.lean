module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArrayCertificate
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellPush
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellMaps
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.LiteralProduct
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Arrays at cell level (*Arithmetic estimates* §12)

Two ingredients.

* Membership in the origin component from uniform arraywise bounds.
  Upgrades the `Tabulates` criterion in OAI.NumberTheory.Transcendence.PeriodRelations.Cloud.Batch.Transfer:
  need not know that the representative of the direct sum is in
  the origin component in advance. Transfer integrability by
  inspecting integer strikes.
* Direct sums commute with tensoring. Keep the small-witness lacing
  predicate of DigitRing, and run the Tabulates calculus with this witness.
  For compatibility with common tensor factors, bring the same factor
  through the lace.

Uses/adapts the aforementioned Transfer, its companion ScoreVariables and the
array API in OAI.NumberTheory.Transcendence.Schanuel.Winding.Basis.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.Batch

open Filter Topology ShiftedLattice OAI.Analysis Circuit MeasureTheory

variable {ι : Type} {J : Reg ι}

/-- Integrability (for subsequent use with `Mean.integral_le`). -/
lemma Mean.integrableOn {U : Filter ι} [U.NeBot] {F : Index J → ℝ → ℝ} {g : ℝ → ℝ}
    (h : ∀ t, Mean U J (fun j ↦ F j t) (g t))
    (hm : ∀ j, Antitone (F j)) (h₀ : ∀ j t, 0 ≤ F j t)
    (hi : ∀ j, IntegrableOn (F j) (Set.Ioi 0)) {a : ℝ}
    (ha : ∀ j, ∫ t in Set.Ioi 0, F j t ≤ a) :
    IntegrableOn g (Set.Ioi 0) := by
  have hf : Antitone g := fun _ _ hxy ↦ (h _).le (h _) fun j ↦ hm j hxy
  have hn (t) : 0 ≤ g t := (Mean.const 0).le (h t) fun j ↦ h₀ j t
  refine (hf.antitoneOn _).integrableOn_Ioi_zero_of_summable ?_ fun t _ ↦ hn t
  rw [← summable_nat_add_iff 1]
  refine summable_of_sum_range_le (c := a) (fun _ ↦ hn _) fun n ↦ ?_
  apply (Mean.sum _ (fun i j ↦ F j (↑(i+1 : ℕ))) _ (fun i ↦ h _)).le (.const a)
  intro j
  exact (((hm j).antitoneOn (Set.Icc 0 n)).sum_range_le_integral (hi j) (fun _ _ ↦ h₀ _ _)).trans
    (ha j)

lemma tendsto_average_exists {U : Ultrafilter ι}
    (f : ∀ i, J i → ℝ) {x : Index J → ℝ}
    (h : ∀ j, Tendsto (fun i ↦ f i (j i)) U (𝓝 (x j))) :
    ∃ y : ℝ, Tendsto (fun i ↦ (∑ t, f i t) / J.dim i) U (𝓝 y) := by
  obtain ⟨j,hj⟩ := choose_worst J (fun i t ↦ |f i t|)
  let M := |x j| + 1
  let g (i) := (∑ t, f i t) / J.dim i
  suffices k : (U.map g : Filter ℝ) ≤ 𝓟 (Set.Icc (-M) M) by
    obtain ⟨y,_,hy⟩ := isCompact_Icc.ultrafilter_le_nhds _ k
    exact ⟨y,hy⟩
  rw [le_principal_iff]
  change ∀ᶠ i in U, (∑ t, f i t) / J.dim i ∈ Set.Icc (-M) M
  filter_upwards [(h j).abs.eventually (ge_mem_nhds (show |x j| < M from lt_add_one _))]
    with i hi
  rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos (J.dim_pos i), div_le_iff₀' (J.dim_pos i)]
  exact (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_sum fun _ _ ↦ (hj i _).trans hi).trans (by simp [Frame.dim]))

variable {W : Env ι} [Sound] {X : Reg ι}
  {p p' : Index J → Sample W X} {q q' : Sample W (J.prod X)}

lemma Laced.mean_volume (h : Laced J X p q) (hc : Cheap W.toPace J)
    {a : Index J → ℝ} (ha : ∀ j, ShiftedLattice.vol (p j).lat = liftH (a j)) :
    ∃ b : ℝ, Mean W.U J a b ∧ ShiftedLattice.vol q.lat = liftH b := by
  obtain ⟨f,hf⟩ := h.curtain
  have hp (j) : Tendsto (fun i ↦ (f i (j i)).vol (W.bell i)) W.U (𝓝 (a j)) := by
    simpa only [vol_floor_lat, hf, liftH_ht, trim_tendsto_iff] using ha j
  obtain ⟨b,hb⟩ := tendsto_average_exists (fun i t ↦ (f i t).vol (W.bell i)) hp
  exact ⟨b, ⟨_,hp,hb⟩, by rwa [Rep.vol_lat, h.vol hf hc, liftH_ht, trim_tendsto_iff]⟩

variable {x x' : Index J → Space W X}

lemma Laced.mean_call (h : Laced J X p q) (k : Laced J X p' q') (hc : Cheap W.toPace J)
    (hx : ∀ j, (p j).lat = (x j).val) (hx' : ∀ j, (p' j).lat = (x' j).val) (s : ℝ) :
    ∃ b, Mean W.U J (fun j ↦ call (x j) (x' j) s) b ∧ call q.lat q'.lat s = liftH b := by
  obtain ⟨a,ha,va⟩ := (h.shift s).mean_volume hc (a := fun j ↦ ShiftedLattice.vol (ShiftedLattice.shift (x j) s))
    (fun j ↦ by rw [Rep.shift_lat, hx, Component.liftH_vol]; rfl)
  obtain ⟨b,hb,vb⟩ := (k.join (h.shift s)).mean_volume hc
    (a := fun j ↦ ShiftedLattice.vol (x' j ⊔ ShiftedLattice.shift (x j) s))
    (fun j ↦ by rw [Rep.merge_lat, Rep.shift_lat, hx, hx', Lat.merge_one, Component.liftH_vol]; rfl)
  refine ⟨_, hb.sub ha, ?_⟩
  rw [map_sub, ← va, ← vb, Rep.merge_lat, Lat.merge_one, Rep.shift_lat]
  rfl

lemma Laced.thin (h : Laced J X p q) (k : Laced J X p' q') (hc : Cheap W.toPace J)
    (hx : ∀ j, (p j).lat = (x j).val) (hx' : ∀ j, (p' j).lat = (x' j).val)
    {M} (hm : ∀ j, dist (x j) (x' j) ≤ M) :
    Thin q.lat q'.lat := by
  choose f hf e using h.mean_call k hc hx hx'
  refine ⟨f, ?_, fun s _ ↦ (e s).le⟩
  refine Mean.integrableOn hf (fun _ ↦ call_anti ..) (fun _ _ ↦ call_nonneg ..)
    (fun _ ↦ integrable_call ..) (a := M^2 / 2) fun j ↦ ?_
  have h₁ := pow_le_pow_left₀ dist_nonneg (hm j) 2
  rw [Priced.dist_sq,
    integral_add ((integrable_call ..)) ((integrable_call ..))] at h₁
  have h₂ : 0 ≤ ∫ s in Set.Ioi 0, call (x' j) (x j) s :=
    integral_nonneg fun _ ↦ call_nonneg ..
  linarith only [h₁,h₂]

lemma Laced.same (h : Laced J X p q) (k : Laced J X p' q') (hc : Cheap W.toPace J)
    (hx : ∀ j, (p j).lat = (x j).val) (hx' : ∀ j, (p' j).lat = (x' j).val)
    {M} (hm : ∀ j, dist (x j) (x' j) ≤ M) :
    Same q.lat q'.lat :=
  ⟨h.thin k hc hx hx' hm, k.thin h hc hx' hx fun j ↦ (dist_comm ..).trans_le (hm j)⟩

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.Batch

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation Batch ShiftedLattice Circuit Matrix
open scoped Kronecker

variable {ι : Type} {W : Env ι} {J : Reg ι} [Sound] {X Y : ThermalReg W.thermalScale}
  {x x' : Index J → Cell W X} {y y' : Cell W ((J.post W).prod X)}

theorem DigitRing.table (h : DigitRing J x y) : Tabulates J x y := by
  obtain ⟨_,_,lace,hp,_,eq⟩ := h
  exact ⟨_,_,lace,fun j ↦ (hp j).2,eq⟩

theorem spool_const [HasCellAction] (J : Reg ι) (x : Cell W X) :
    DigitRing J (fun _ ↦ x) (cellO W (J.post W) ⊠ x) := by
  obtain ⟨p,hp,ep⟩ := x.small
  have ho := Rep.small_origin W J
  unfold DigitRing
  rw [Cell.pack_val _ _ ho hp rfl ep.symm, ← Rep.rescale_lat]
  exact ⟨_,_,laced_repeat J X p _ (fun _ ↦ rfl), fun _ ↦ ⟨hp,ep⟩, (ho.prod hp).rescale _, rfl⟩

theorem spool_base [HasCellAction] (J : Reg ι) (X : ThermalReg W.thermalScale) :
    DigitRing J (fun _ ↦ cellO W X) (cellO W ((J.post W).prod X)) := by
  rw [← Cell.base_eq, ← Cell.base_eq, Anchor.base_pair]
  exact spool_const ..

theorem array_member [HasCellAction] {p : Index J → Sample W X} {q : Sample W (J.prod X)}
    (lace : Laced J X p q) (hc : Cheap W.toPace J)
    (hp : ∀ j, (p j).lat = (x j).val)
    {M} (hm : ∀ j, dist (cellO W X) (x j) ≤ M) :
    Same (origin W (J.prod X)) q.lat := by
  obtain ⟨_,_,h,a,b⟩ := (spool_base J X).table
  simpa only [b] using! h.same lace hc (x := fun _ ↦ (cellO W X).point)
    (x' := fun j ↦ (x j).point) a hp hm

lemma DigitRing.sup (h : DigitRing J x y) (k : DigitRing J x' y') :
    DigitRing J (fun j ↦ x j ⊔ x' j) (y ⊔ y') := by
  obtain ⟨_,_,a,pa,qa,ea⟩ := h
  obtain ⟨_,_,b,pb,qb,eb⟩ := k
  refine ⟨_,_,a.join b, fun j ↦ ⟨(pa j).1.merge (pb j).1 _, ?_⟩, qa.merge qb _, ?_⟩
  · rw [Rep.merge_lat, (pa j).2, (pb j).2, Lat.merge_one]; rfl
  · rw [Rep.merge_lat, ea, eb, Lat.merge_one]; rfl

lemma DigitRing.inf (h : DigitRing J x y) (k : DigitRing J x' y') :
    DigitRing J (fun j ↦ x j ⊓ x' j) (y ⊓ y') := by
  obtain ⟨_,_,a,pa,qa,ea⟩ := h
  obtain ⟨_,_,b,pb,qb,eb⟩ := k
  refine ⟨_,_,a.meet b, fun j ↦ ⟨(pa j).1.guardAlong (pb j).1 _, ?_⟩, qa.guardAlong qb _, ?_⟩
  · rw [Rep.guardAlong_lat, (pa j).2, (pb j).2, Lat.guardAlong_one]; rfl
  · rw [Rep.guardAlong_lat, ea, eb, Lat.guardAlong_one]; rfl

lemma DigitRing.shift (h : DigitRing J x y) (s : ℝ) :
    DigitRing J (fun j ↦ ShiftedLattice.shift (x j) s) (ShiftedLattice.shift y s) := by
  obtain ⟨_,_,a,p,q,e⟩ := h
  refine ⟨_,_,a.shift s, fun j ↦ ⟨(p j).1.shift _, ?_⟩, q.shift _, ?_⟩
  · rw [Rep.shift_lat, (p j).2]; rfl
  · rw [Rep.shift_lat, e]; rfl

lemma DigitRing.pushes (h : DigitRing J x y)
    {z : Index J → Cell W Y} {w : Cell W ((J.post W).prod Y)}
    (M : ∀ i, J i → Matrix (Y i) (X i) ℂ)
    (k : ∀ j, Pushes (x j) (z j) (fun i ↦ M i (j i)))
    (f : Pushes y w (fun i ↦ OAI.Analysis.MatrixNorm.rowBlockDiagonal (M i))) :
    DigitRing J z w := by
  classical
  let u : Index J := fun _ ↦ Classical.ofNonempty
  have hs (i) (t) : Surj (M i t) := by
    simpa using (k (Function.update u i t)).surj i
  obtain ⟨_,_,a,p,q,e⟩ := h
  refine ⟨_,_,a.push (k u).peer.fits M hs f.surj, fun j ↦ ⟨((p j).1.rescale _).push .., ?_⟩,
    (q.rescale _).push .., ?_⟩
  · rw [Rep.push_lat, Rep.rescale_lat, (p j).2, (k j).push]
  · rw [Rep.push_lat, Rep.rescale_lat, e, f.push]

section
omit [Sound]
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]
  [DecidableEq I] [DecidableEq X] [DecidableEq Y]

private lemma eye_assoc (t : I) :
    eye (X × Y) t * (Equiv.prodAssoc _ _ _).pmat ℂ = eye X t ⊗ₖ (1 : Matrix Y Y ℂ) := by
  ext ⟨x,y⟩ ⟨⟨i,x'⟩,y'⟩
  by_cases h : y = y' <;>
    simp [h, Equiv.mul_pmat, kroneckerMap_apply, eye_apply, one_apply, ite_and]

private lemma pin_assoc (t : I) :
    (Equiv.prodAssoc _ _ _).pmat ℂ * (pin X t ⊗ₖ (1 : Matrix Y Y ℂ)) = pin (X × Y) t := by
  ext ⟨i,x,y⟩ ⟨x',y'⟩
  by_cases h : y = y' <;>
    simp [h, Equiv.pmat_mul, kroneckerMap_apply, pin_apply, one_apply, ite_and]

end

lemma DigitRing.pack [HasCellAction] (h : DigitRing J x y) (z : Cell W Y) :
    DigitRing J (fun j ↦ x j ⊠ z) (run assocG (y ⊠ z)) := by
  let g : ((J.post W) ◇ X) ◇ Y ⇝ _ := assocG
  obtain ⟨p,q,h,hp,hq,e⟩ := h
  obtain ⟨r,hr,er⟩ := z.small
  unfold DigitRing
  rw [Cell.run_val, MatrixIso.act, Cell.pack_val _ _ hq hr e.symm er.symm,
    ← Rep.rescale_lat, ← Rep.rescale_lat, ← Rep.push_lat]
  refine ⟨fun j ↦ ((p j).prod r).rescale (Pace.fits_of_eq (Reg.bulk_prod ..).symm), _,
    ?_, ?_, (((hq.prod hr).rescale _).rescale _).push .., rfl⟩
  · constructor
    · obtain ⟨f,hf⟩ := h.curtain
      refine ⟨fun i t ↦ (f i t).prod (r.pp i), fun j i ↦ ?_⟩
      rw [Rep.rescale_pp, Rep.prod_pp, hf]
    · intro j
      rw [Rep.push_lit]
      have m : (fun i ↦ eye ((X ◇ Y) i) (j i) * g.mat i) =
          (fun i ↦ eye (X i) (j i) ⊗ₖ (1 : Matrix (Y i) _ ℂ)) :=
        funext fun i ↦ eye_assoc _
      rw [m]
      exact (h.fromEye j).prod_left r
    · intro j
      suffices k : (fun i ↦ pin ((X ◇ Y) i) (j i)) =
          (fun i ↦ g.mat i * (pin _ (j i) ⊗ₖ (1 : Matrix (Y i) _ ℂ))) by
        rw [k]
        exact (Rep.lit_push _ _ _ g.surj).comp ((h.viaPin j).prod_left r)
      exact funext fun i ↦ (pin_assoc _).symm
  · intro j
    refine ⟨((hp j).1.prod hr).rescale _, ?_⟩
    rw [Rep.rescale_lat, Cell.pack_val _ _ (hp j).1 hr (hp j).2.symm er.symm]

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
