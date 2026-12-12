module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Lattice
public import OAI.Analysis.PermutationMatrix

/-!
# Further API on the presentation lattice

* Lattice/calculus: arrow rules, push and pull, direct sums;
  shift and call;
  push and pull contraction via defect.
* Changing scale in the above operations.
* Permutations and splitting: volume addition for complementary push/pull.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ShiftedLattice Filter Topology Matrix

section

variable {A B C : Type} [Fintype A]

lemma Inj.one [DecidableEq A] : Inj (1 : Matrix A A ℂ) := by
  intro x y
  rw [one_mulVec, one_mulVec]
  exact id

lemma Inj.mul [Fintype B] {M : Matrix C B ℂ} {N : Matrix B A ℂ}
    (h : Inj M) (k : Inj N) : Inj (M * N) := by
  intro x y e
  exact k (h (by rw [mulVec_mulVec, mulVec_mulVec]; exact e))

lemma Surj.pmat [DecidableEq A] (e : A ≃ B) : Surj (e.pmat ℂ) := fun y =>
  ⟨y ∘ e, by rw [Equiv.pmat_mulVec]; funext b; simp⟩

lemma Inj.pmat [DecidableEq A] (e : A ≃ B) : Inj (e.pmat ℂ) := by
  intro x y h
  rw [Equiv.pmat_mulVec, Equiv.pmat_mulVec] at h
  funext a
  simpa using congrFun h (e a)

lemma Surj.right [Fintype B] [DecidableEq B] {M : Matrix B A ℂ} (h : Surj M) :
    ∃ N : Matrix A B ℂ, M * N = 1 :=
  mulVec_surjective_iff_exists_right_inverse.mp h

lemma Surj.of_right [Fintype B] [DecidableEq B] {M : Matrix B A ℂ} {N : Matrix A B ℂ}
    (h : M * N = 1) : Surj M :=
  mulVec_surjective_iff_exists_right_inverse.mpr ⟨_, h⟩

lemma Inj.of_left [Fintype B] [DecidableEq A] {M : Matrix B A ℂ} {N : Matrix A B ℂ}
    (h : N * M = 1) : Inj M :=
  Function.LeftInverse.injective (g := N.mulVec) fun _ => by rw [mulVec_mulVec, h, one_mulVec]

end

variable {ι : Type} {W : Env ι} {d e : Bulk ι} {X Y Z T : Frame ι}
    {x x' : Lat W d X} {y y' : Lat W d Y} {M : Mats Y X}

namespace Lat

variable [Sound]

lemma pull_one (x : Lat W d X) :
    x.pull X 1 (fun _ => Inj.one) = x :=
  eq_of_forall_le_iff fun _ => le_pull

lemma pull_pull (z : Lat W d Z) (Y X : Frame ι) (N : Mats Z Y) (M : Mats Y X)
    (hn : ∀ i, Inj (N i)) (hm : ∀ i, Inj (M i)) :
    (z.pull Y N hn).pull X M hm =
      z.pull X _ (fun i => (hn i).mul (hm i)) :=
  eq_of_forall_le_iff fun _ => by rw [le_pull, arrow_pull, le_pull]

lemma pull_congr {hm : ∀ i, Inj (M i)} {M' : Mats Y X} {hm' : ∀ i, Inj (M' i)}
    (y : Lat W d Y) (e : ∀ᶠ i in W.U, M i = M' i) :
    y.pull X M hm = y.pull X M' hm' :=
  eq_of_forall_le_iff fun _ => by
    rw [le_pull, le_pull]
    exact ⟨fun h => h.congr e, fun h => h.congr (e.mono fun _ => Eq.symm)⟩

lemma push_sup (x x' : Lat W d X) (Y : Frame ι) (M : Mats Y X)
    (h : ∀ i, Surj (M i)) :
    (x ⊔ x').push Y M h = x.push Y M h ⊔ x'.push Y M h :=
  eq_of_forall_ge_iff fun _ => by rw [sup_le_iff, push_le, sup_arrow, push_le, push_le]

lemma pull_inf (y y' : Lat W d Y) (X : Frame ι) (M : Mats Y X)
    (h : ∀ i, Inj (M i)) :
    (y ⊓ y').pull X M h = y.pull X M h ⊓ y'.pull X M h :=
  eq_of_forall_le_iff fun _ => by rw [le_inf_iff, le_pull, arrow_inf, le_pull, le_pull]

lemma merge_eq_sup (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X)
    (h : ∀ i, Surj (M i)) :
    x.merge y M = x.push Y M h ⊔ y :=
  eq_of_forall_ge_iff fun _ => by rw [merge_le, sup_le_iff, push_le]

lemma guardAlong_eq_inf (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X)
    (h : ∀ i, Inj (M i)) :
    x.guardAlong y M = x ⊓ y.pull X M h :=
  eq_of_forall_le_iff fun _ => by rw [le_guardAlong, le_inf_iff, le_pull]

lemma merge_pull (x : Lat W d X) (Y : Frame ι) (M : Mats Y X) (N : Mats X Y)
    (h : ∀ i, Surj (M i)) (k : ∀ i, Inj (N i)) (hmn : ∀ i, M i * N i = 1) :
    x.merge (x.pull Y N k) M = x.push Y M h := by
  rw [merge_eq_sup _ _ _ h, sup_eq_left]
  have t := (x.arrow_push Y M h).comp (x.pull_arrow Y N k)
  simpa [hmn] using! t

lemma le_sum {z : Lat W d (X.sum Y)} :
    z ≤ x.sum y ↔ z.Arrow x (fun _ => fromCols 1 0) ∧ z.Arrow y (fun _ => fromCols 0 1) := by
  rw [← arrow_one_iff, ← arrow_rows]
  simp only [fromRows_fromCols_eq_fromBlocks, fromBlocks_one]
  rfl

lemma sum_mono (h : x ≤ x') (k : y ≤ y') : x.sum y ≤ x'.sum y' := by
  obtain ⟨a,b⟩ := le_sum.mp (le_refl (x.sum y))
  exact le_sum.mpr ⟨a.post h, b.post k⟩

lemma sup_sum (x x' : Lat W d X) (y y' : Lat W d Y) :
    x.sum y ⊔ x'.sum y' = (x ⊔ x').sum (y ⊔ y') :=
  eq_of_forall_ge_iff fun _ => by
    simp only [sup_le_iff, sum_le, sup_arrow]
    exact and_and_and_comm

lemma inf_sum (x x' : Lat W d X) (y y' : Lat W d Y) :
    x.sum y ⊓ x'.sum y' = (x ⊓ x').sum (y ⊓ y') :=
  eq_of_forall_le_iff fun _ => by
    simp only [le_inf_iff, le_sum, arrow_inf]
    exact and_and_and_comm

lemma blocks_arrow {z : Lat W d Z} {t : Lat W d T} {N : Mats T Z} :
    (x.sum z).Arrow (y.sum t) (fun i => fromBlocks (M i) 0 0 (N i)) ↔
      x.Arrow y M ∧ z.Arrow t N := by
  simp only [← fromRows_fromCols_eq_fromBlocks, arrow_rows, arrow_cols]
  rw [and_iff_left_of_imp (b := (z.Arrow y (fun _ => 0))) (fun _ => arrow_zero ..)]
  rw [and_iff_right_of_imp (a := (x.Arrow t (fun _ => 0))) (fun _ => arrow_zero ..)]

lemma Arrow.shift (h : x.Arrow y M) (s : ℝ) :
    (ShiftedLattice.shift x s).Arrow (ShiftedLattice.shift y s) M := by
  rw [shift_eq, push_arrow]
  simp_rw [← dilation_mul]
  exact (y.arrow_push ..).comp h

lemma shift_arrow {s : ℝ} : (shift x s).Arrow y M ↔ x.Arrow (shift y (-s)) M :=
  ⟨fun h => by simpa using h.shift (-s), fun h => by simpa using h.shift s⟩

lemma arrow_shift {s : ℝ} : x.Arrow (shift y s) M ↔ (shift x (-s)).Arrow y M :=
  ⟨fun h => by simpa using h.shift (-s), fun h => by simpa using h.shift s⟩

lemma push_shift (x : Lat W d X) (Y : Frame ι) (M : Mats Y X)
    (h : ∀ i, Surj (M i)) (s : ℝ) :
    (shift x s).push Y M h = shift (x.push Y M h) s :=
  eq_of_forall_ge_iff fun _ => by rw [push_le, shift_arrow, ← push_le (hm := h), le_shift_neg_iff]

lemma pull_shift (y : Lat W d Y) (X : Frame ι) (M : Mats Y X)
    (h : ∀ i, Inj (M i)) (s : ℝ) :
    (shift y s).pull X M h = shift (y.pull X M h) s :=
  eq_of_forall_le_iff fun _ => by rw [le_pull, arrow_shift, ← le_pull (hm := h), shift_neg_le_iff]

lemma shift_sum (x : Lat W d X) (y : Lat W d Y) (s : ℝ) :
    shift (x.sum y) s = (shift x s).sum (shift y s) :=
  eq_of_forall_ge_iff fun _ => by
    rw [← le_shift_neg_iff, sum_le, sum_le, shift_arrow, shift_arrow]

lemma gap_sum (x x' : Lat W d X) (y y' : Lat W d Y) :
    gap (x.sum y) (x'.sum y') = gap x x' + gap y y' := by
  rw [gap, sup_sum, vol_sum, vol_sum, add_sub_add_comm]; rfl

lemma call_sum (x x' : Lat W d X) (y y' : Lat W d Y) (s : ℝ) :
    call (x.sum y) (x'.sum y') s = call x x' s + call y y' s := by
  rw [call, shift_sum, gap_sum]; rfl

lemma gap_push (x x' : Lat W d X) (Y : Frame ι) (M : Mats Y X)
    (h : ∀ i, Surj (M i)) :
    gap (x.push Y M h) (x'.push Y M h) ≤ gap x x' := by
  let z := x'.push Y M h
  have e : x ⊓ x' ≤ x.guardAlong z M :=
    le_guardAlong.mpr ⟨inf_le_left, (x'.arrow_push ..).pre inf_le_right⟩
  have m := vol_mono e
  rw [gap, ← merge_eq_sup, gap_eq_inf]
  change vol (x.merge z M) - vol z ≤ _
  linarith only [defect x z M, m]

lemma gap_pull (y y' : Lat W d Y) (X : Frame ι) (M : Mats Y X)
    (h : ∀ i, Inj (M i)) :
    gap (y.pull X M h) (y'.pull X M h) ≤ gap y y' := by
  let z := y.pull X M h
  have e : z.merge y' M ≤ y ⊔ y' :=
    merge_le.mpr ⟨(y.pull_arrow ..).post le_sup_left, le_sup_right⟩
  have m := vol_mono e
  rw [gap_eq_inf, ← guardAlong_eq_inf, gap]
  change vol z - vol (z.guardAlong y' M) ≤ _
  linarith only [defect z y' M, m]

lemma call_push (x x' : Lat W d X) (Y : Frame ι) (M : Mats Y X)
    (h : ∀ i, Surj (M i)) (s : ℝ) :
    call (x.push Y M h) (x'.push Y M h) s ≤ call x x' s := by
  rw [call, ← push_shift]
  exact gap_push ..

lemma call_pull (y y' : Lat W d Y) (X : Frame ι) (M : Mats Y X)
    (h : ∀ i, Inj (M i)) (s : ℝ) :
    call (y.pull X M h) (y'.pull X M h) s ≤ call y y' s := by
  rw [call, ← pull_shift]
  exact gap_pull ..

lemma Arrow.rescale (h : x.Arrow y M) (p : W.Fits d e) :
    (x.rescale p).Arrow (y.rescale p) M :=
  Rep.lat_arrow.mpr (Rep.Arrow.rescale h p)

lemma rescale_mono (h : x ≤ x') (p : W.Fits d e) :
    x.rescale p ≤ x'.rescale p :=
  Arrow.rescale h p

omit [Sound] in
@[simp] lemma rescale_self (x : Lat W d X) (p : W.Fits d d) : x.rescale p = x :=
  x.rep_lat

@[simp] lemma rescale_rescale {f : Bulk ι} (x : Lat W d X)
    (p : W.Fits d e) (q : W.Fits e f) :
    (x.rescale p).rescale q = x.rescale (p.trans q) :=
  (Rep.rescale_lat (x.rep.rescale p) q).symm

lemma rescale_arrow (p : W.Fits d e) (q : W.Fits e d) :
    (x.rescale p).Arrow (y.rescale p) M ↔ x.Arrow y M :=
  ⟨fun h => by simpa using h.rescale q, fun h => h.rescale p⟩

lemma rescale_le (p : W.Fits d e) (q : W.Fits e d) :
    x.rescale p ≤ x'.rescale p ↔ x ≤ x' := rescale_arrow p q

lemma rescale_injective (p : W.Fits d e) (q : W.Fits e d) :
    Function.Injective (fun x : Lat W d X => x.rescale p) :=
  Function.LeftInverse.injective (g := fun y => y.rescale q) fun x => by simp

lemma rescale_push (x : Lat W d X) (p : W.Fits d e) (Y : Frame ι) (M : Mats Y X)
    (h : ∀ i, Surj (M i)) :
    (x.push Y M h).rescale p = (x.rescale p).push Y M h := by
  rw [push, ← Rep.rescale_lat]
  exact (x.rep.rescale p).push_lat Y M h

lemma rescale_pull (y : Lat W d Y) (p : W.Fits d e) (X : Frame ι) (M : Mats Y X)
    (h : ∀ i, Inj (M i)) :
    (y.pull X M h).rescale p = (y.rescale p).pull X M h := by
  rw [pull, ← Rep.rescale_lat]
  exact (y.rep.rescale p).pull_lat X M h

lemma rescale_sum (x : Lat W d X) (y : Lat W d Y) (p : W.Fits d e) :
    (x.sum y).rescale p = (x.rescale p).sum (y.rescale p) := by
  rw [sum, ← Rep.rescale_lat]
  exact Rep.sum_lat (x.rep.rescale p) (y.rep.rescale p)

lemma rescale_merge (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X) (p : W.Fits d e) :
    (x.merge y M).rescale p = (x.rescale p).merge (y.rescale p) M := by
  rw [merge, rescale_push, rescale_sum]
  rfl

lemma rescale_guardAlong (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X) (p : W.Fits d e) :
    (x.guardAlong y M).rescale p = (x.rescale p).guardAlong (y.rescale p) M := by
  rw [guardAlong, rescale_pull, rescale_sum]
  rfl

lemma rescale_sup (x x' : Lat W d X) (p : W.Fits d e) :
    (x ⊔ x').rescale p = x.rescale p ⊔ x'.rescale p :=
  rescale_merge ..

lemma rescale_inf (x x' : Lat W d X) (p : W.Fits d e) :
    (x ⊓ x').rescale p = x.rescale p ⊓ x'.rescale p :=
  rescale_guardAlong ..

lemma rescale_shift (x : Lat W d X) (r : ℝ) (p : W.Fits d e) :
    (shift x r).rescale p = shift (x.rescale p) r :=
  rescale_push ..

lemma vol_rescale (p : W.Fits d e) {r : ℝ} (h : vol x = algebraMap ℝ _ r) :
    vol (x.rescale p) = algebraMap ℝ _ (r * W.ratio d e) := by
  rw [rescale, Rep.vol_lat]
  exact trim_tendsto_iff.mpr (p.tendsto_rescale (trim_tendsto_iff.mp h))

lemma vol_sub_rescale {z : Lat W d Y} (p : W.Fits d e) {r : ℝ}
    (h : vol x - vol z = algebraMap ℝ _ r) :
    vol (x.rescale p) - vol (z.rescale p) = algebraMap ℝ _ (r * W.ratio d e) := by
  rw [rescale, rescale, Rep.vol_lat, Rep.vol_lat]
  change x.rep.vol - z.rep.vol = _ at h
  simp only [Rep.vol, ← trim_sub, Rep.rescale_pp, ← sub_div, trim_tendsto_iff] at h ⊢
  exact p.tendsto_rescale h

lemma gap_rescale (p : W.Fits d e) {r : ℝ} (h : gap x x' = algebraMap ℝ _ r) :
    gap (x.rescale p) (x'.rescale p) = algebraMap ℝ _ (r * W.ratio d e) := by
  rw [gap, ← rescale_sup]
  exact vol_sub_rescale p h

lemma call_rescale (p : W.Fits d e) {s r : ℝ} (h : call x x' s = algebraMap ℝ _ r) :
    call (x.rescale p) (x'.rescale p) s = algebraMap ℝ _ (r * W.ratio d e) := by
  rw [call, ← rescale_shift]
  exact gap_rescale p h

lemma gap_rescale_le (p : W.Fits d e) {r : ℝ} (h : gap x x' ≤ algebraMap ℝ _ r) :
    gap (x.rescale p) (x'.rescale p) ≤ algebraMap ℝ _ (r * W.ratio d e) := by
  have H : gap x x' = algebraMap ℝ _ ((gap x x').toReal) := by
    have h₀ : algebraMap ℝ _ 0 ≤ gap x x' := (map_zero _).le.trans (gap_nonneg ..)
    change _ ≤ (x ⊔ x').rep.vol - x'.rep.vol at h₀
    rw [gap] at h ⊢
    simp only [show vol = fun z : Lat W d X => z.rep.vol from rfl, Rep.vol, ← trim_sub] at h h₀ ⊢
    exact trim_bounded h₀ h
  rw [gap_rescale p H]
  rw [H] at h
  rw [(algebraMap_strictMono _).le_iff_le] at h ⊢
  exact mul_le_mul_of_nonneg_right h p.ratio_nonneg

lemma call_rescale_le (p : W.Fits d e) {s r : ℝ} (h : call x x' s ≤ algebraMap ℝ _ r) :
    call (x.rescale p) (x'.rescale p) s ≤ algebraMap ℝ _ (r * W.ratio d e) := by
  rw [call, ← rescale_shift]
  exact gap_rescale_le p h

end Lat

lemma Lat.Arrow.smul [Sound] (h : x.Arrow y M) {N : Mats Y X} {r : ℝ}
    (hn : ∀ᶠ i in W.U, ∃ c : ℂ, ‖c‖ ≤ Real.exp (r / W.t i) ∧ N i = c • M i) :
    x.Arrow (ShiftedLattice.shift y r) N := by
  classical
  let P i := ∃ c : ℂ, ‖c‖ ≤ Real.exp (r / W.t i) ∧ N i = c • M i
  let a : ι → ℂ := fun i =>
    if ha : P i then ha.choose / (Real.exp (r / W.t i) : ℂ) else 0
  have ha (i) : ‖a i‖ ≤ 1 := by
    unfold a
    split
    · rename_i hc
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (div_le_one (Real.exp_pos _)).mpr hc.choose_spec.1
    · simp
  have s : y.Arrow y (fun i => a i • 1) := (Kit.laws.scalar y.rep a ha).arrow
  rw [Lat.shift_eq]
  refine ((y.arrow_push ..).comp (s.comp h)).congr ?_
  filter_upwards [hn] with i hi
  rw [hi.choose_spec.2]
  simp [dilation, a, dite_eq_left (show P i from hi), smul_smul]

lemma Lat.Arrow.of_shift [Sound] {R : Reg ι} {x : Lat W R.bulk X}
    {y : Floor W R} {M : Mats R.toFrame X}
    (h : ∀ r : ℝ, 0 < r → x.Arrow (ShiftedLattice.shift y r) M) : x.Arrow y M := by
  have hlo : y ≤ x.merge y M := (Lat.merge_le.mp le_rfl).2
  rw [Lat.arrow_iff_merge_vol]
  refine le_antisymm ?_ (vol_mono hlo)
  apply trim_gap
  intro r hr
  change vol (x.merge y M) ≤ vol y + _
  rw [← Floor.vol_shift]
  exact vol_mono (Lat.merge_le.mpr ⟨h _ hr, le_shift y hr.le⟩)

/-! ## Reindexing and volume splitting -/

namespace Rep

variable {p : Rep W d X}

lemma lit_reindex [Kit] (p : Rep W d X) (Y : Frame ι) (s : ∀ i, X i ≃ Y i) :
    p.Lit (p.reindex Y s) (fun i => (s i).pmat ℂ) := by
  classical
  apply lit_of_cost_zero
  intro i
  refine ⟨_, Kit.identity (p.pp i).portLayout, fun v x hx => ?_⟩
  apply (PP.sol_reindex (p.pp i) (s i) ..).mpr
  rw [Equiv.pmat_mulVec, one_mulVec]
  simpa [Function.comp_def] using hx

lemma reindex_lit [Kit] (p : Rep W d X) (Y : Frame ι) (s : ∀ i, X i ≃ Y i) :
    (p.reindex Y s).Lit p (fun i => (s i).symm.pmat ℂ) := by
  classical
  apply lit_of_cost_zero
  intro i
  refine ⟨_, Kit.identity (p.pp i).portLayout, fun v y hy => ?_⟩
  rw [Equiv.pmat_mulVec, one_mulVec]
  exact (PP.sol_reindex (p.pp i) (s i) ..).mp hy

end Rep

/-- Reindexing at fixed scale. -/
def Lat.reindex (x : Lat W d X) (Y : Frame ι) (s : ∀ i, X i ≃ Y i) : Lat W d Y :=
  x.push Y _ (fun i => .pmat (s i))

namespace Lat
variable [Sound]

lemma push_eq_of_inverse {N : Mats X Y} {hm : ∀ i, Surj (M i)}
    (hmn : ∀ i, M i * N i = 1) (h : x.Arrow y M) (k : y.Arrow x N) :
    x.push Y M hm = y := by
  refine le_antisymm (push_le.mpr h) ?_
  simpa [hmn] using! (x.arrow_push Y M hm).comp k

lemma pull_eq_of_inverse {N : Mats X Y} {hm : ∀ i, Inj (M i)}
    (hnm : ∀ i, N i * M i = 1) (h : x.Arrow y M) (k : y.Arrow x N) :
    y.pull X M hm = x := by
  refine le_antisymm ?_ (le_pull.mpr h)
  simpa [hnm] using! k.comp (y.pull_arrow X M hm)

end Lat

lemma Rep.reindex_lat [Sound] (p : Rep W d X) (Y : Frame ι) (s : ∀ i, X i ≃ Y i) :
    (p.reindex Y s).lat = p.lat.reindex Y s :=
  (Lat.push_eq_of_inverse (fun _ => Equiv.pmat_mul_symm _) (p.lit_reindex Y s).lat_arrow
    (p.reindex_lit Y s).lat_arrow).symm

lemma Lat.vol_reindex [Sound] (x : Lat W d X) (Y : Frame ι) (s : ∀ i, X i ≃ Y i) :
    vol (x.reindex Y s) = vol x := by
  obtain ⟨p,rfl⟩ := x.exists_rep
  rw [← Rep.reindex_lat, Rep.vol_lat, Rep.vol_lat]
  simp only [Rep.vol, Rep.reindex_pp, Totals.reindex]

namespace Rep

/-- Condition at zero in first block. -/
@[implicit_reducible]
def fiber (p : Rep W d (X.sum Y)) : Rep W d Y where
  pp i := (p.pp i).fiber
  size := by simpa only [PP.size_fiber] using p.size
  rad := p.rad

@[simp] lemma fiber_pp (p : Rep W d (X.sum Y)) (i : ι) :
    p.fiber.pp i = (p.pp i).fiber := rfl

lemma lit_fiber {p : Rep W d (X.sum Y)} {q : Rep W d Z} {N : Mats Y Z} :
    q.Lit p.fiber N ↔ q.Lit p (fun i => fromRows 0 (N i)) := by
  simp only [Lit, fiber_pp, PP.Action, PP.sol_fiber, fromRows_mulVec, zero_mulVec]
  rfl

lemma fiber_lat [Sound] (p : Rep W d (X.sum Y)) :
    p.fiber.lat = p.lat.pull Y _ (fun _ => .inr _ _) := by
  let q := p.pull Y _ (fun _ => .inr _ _)
  rw [← pull_lat]
  change _ = q.lat
  have h (r : Rep W d Y) : r.Lit p.fiber 1 ↔ r.Lit q 1 := by
    simp [lit_fiber, q, lit_pull]
  exact le_antisymm ((h _).mp (lit_one _)).lat_le ((h _).mpr (lit_one _)).lat_le

end Rep

lemma Lat.vol_split [Sound] (z : Lat W d (X.sum Y)) :
    vol (z.push X _ (fun _ => .fst _ _)) +
      vol (z.pull Y _ (fun _ => .inr _ _)) = vol z := by
  obtain ⟨p,rfl⟩ := z.exists_rep
  rw [← Rep.push_lat, ← Rep.fiber_lat, Rep.vol_lat, Rep.vol_lat, Rep.vol_lat]
  simp only [Rep.vol, Rep.push_pp, Rep.fiber_pp, ← trim_add, ← add_div, Totals.fiber]

namespace Lat

variable [Sound]

lemma push_eq_pull (x : Lat W d X) (Y : Frame ι) (M : Mats Y X) (N : Mats X Y)
    (hm : ∀ i, Surj (M i)) (hn : ∀ i, Inj (N i))
    (hmn : ∀ i, M i * N i = 1) (hnm : ∀ i, N i * M i = 1) :
    x.push Y M hm = x.pull Y N hn :=
  push_eq_of_inverse hmn (arrow_pull.mpr (by simpa only [hnm] using! x.arrow_one)) (x.pull_arrow ..)

/-- Rectangular unitary change of frame. -/
lemma vol_push_unitary (x : Lat W d X) (Y : Frame ι) (M : Mats Y X)
    (hm : ∀ i, Surj (M i)) (h : ∀ i, M i * (M i)ᴴ = 1)
    (k : ∀ i, (M i)ᴴ * M i = 1) :
    vol (x.push Y M hm) = vol x := by
  let s : ∀ i, Y i ≃ X i := fun i =>
    Fintype.equivOfCardEq (le_antisymm (hm i).card_le (Inj.of_left (k i)).card_le)
  rw [← vol_reindex _ X s, reindex, push_push, vol_gl]
  have d1 (i) : ‖((s i).pmat ℂ * M i).det‖ = 1 := by
    apply CStarRing.norm_of_mem_unitary
    apply Matrix.det_of_mem_unitary
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc (M i), h]
    simp
  simp [d1]

lemma vol_pull_unitary (x : Lat W d X) (Y : Frame ι) (M : Mats X Y)
    (hm : ∀ i, Inj (M i)) (h : ∀ i, M i * (M i)ᴴ = 1)
    (k : ∀ i, (M i)ᴴ * M i = 1) :
    vol (x.pull Y M hm) = vol x := by
  rw [← push_eq_pull x Y (fun i => (M i)ᴴ) M (fun i => Surj.of_right (k i)) hm k h]
  apply vol_push_unitary <;> simpa

/-- Volume splitting using arbitrary orthogonal blocks. -/
lemma vol_split_unitary (z : Lat W d Z) (X Y : Frame ι)
    (P : Mats X Z) (Q : Mats Z Y)
    (hp : ∀ i, Surj (P i)) (hq : ∀ i, Inj (Q i))
    (h : ∀ i, let U := fromRows (P i) (Q i)ᴴ; U * Uᴴ = 1)
    (k : ∀ i, let U := fromRows (P i) (Q i)ᴴ; Uᴴ * U = 1) :
    vol (z.push X P hp) + vol (z.pull Y Q hq) = vol z := by
  let U : Mats (X.sum Y) Z := fun i => fromRows (P i) (Q i)ᴴ
  have hu (i) : Surj (U i) := Surj.of_right (h i)
  rw [← vol_push_unitary z _ U hu h k, ← vol_split]
  congr 1
  · rw [push_push]
    simp [U, fromCols_mul_fromRows]
  · rw [push_eq_pull z _ U (fun i => (U i)ᴴ) hu (fun i => Inj.of_left (h i)) h k, pull_pull]
    simp [U, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]

lemma sum_push (x : Lat W d X) (z : Lat W d Z) (Y T : Frame ι)
    (M : Mats Y X) (N : Mats T Z)
    (h : ∀ i, Surj (M i)) (k : ∀ i, Surj (N i)) :
    (x.push Y M h).sum (z.push T N k) =
      (x.sum z).push (Y.sum T) _ (fun i => (h i).blocks (k i)) := by
  apply eq_of_forall_ge_iff
  intro w
  rw [sum_le, push_arrow, push_arrow, push_le]
  simp only [fromRows_mul, Matrix.one_mul, Matrix.zero_mul,
    ← arrow_cols, fromCols_fromRows_eq_fromBlocks]

lemma sum_pull (y : Lat W d Y) (t : Lat W d T) (X Z : Frame ι)
    (M : Mats Y X) (N : Mats T Z)
    (h : ∀ i, Inj (M i)) (k : ∀ i, Inj (N i))
    (h' : ∀ i, Inj (fromBlocks (M i) 0 0 (N i))) :
    (y.pull X M h).sum (t.pull Z N k) = (y.sum t).pull (X.sum Z) _ h' := by
  apply eq_of_forall_le_iff
  intro w
  rw [le_sum, arrow_pull, arrow_pull, le_pull]
  simp only [mul_fromCols, Matrix.mul_one, Matrix.mul_zero,
    ← arrow_rows, fromRows_fromCols_eq_fromBlocks]

end Lat

lemma Inj.blocks {A B C D : Type} [Fintype A] [Fintype C]
    {M : Matrix B A ℂ} {N : Matrix D C ℂ} (h : Inj M) (k : Inj N) :
    Inj (fromBlocks M 0 0 N) := by
  intro x y e
  simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add] at e
  have u : x ∘ Sum.inl = y ∘ Sum.inl := h (funext fun b => congrFun e (.inl b))
  have v : x ∘ Sum.inr = y ∘ Sum.inr := k (funext fun d => congrFun e (.inr d))
  ext (a|c)
  · exact congrFun u a
  · exact congrFun v c

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
