module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.VaryingRadii


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice CAT Circuit Filter JetCost
open scoped Topology Kronecker

open Matrix LatticeAction

variable {ι J : Type} {k : ℕ+} {p : ι → ℕ+} {w : ThermalScale ι} {M : ℝ}

abbrev long (k : ℕ+) (p : ι → ℕ+) (b : ι) : ℕ+ := k * p b

def pitch (k : ℕ+) (M : ℝ) := M / k.val

lemma pitch_pos (k : ℕ+) (h : 0 < M) : 0 < pitch k M :=
  div_pos h (by positivity)

lemma pitch_mul (k : ℕ+) (M : ℝ) : pitch k M * k.val = M :=
  div_mul_cancel₀ _ (by positivity)

lemma Span.long (hp : Span w p (pitch k M)) :
    Span w (JetWidths.long k p) M := by
  unfold JetWidths.long
  simpa only [mul_comm _ k, pitch_mul] using hp.prod k

lemma Span.bankRatio (hp : Span w p (pitch k M)) (X : ThermalReg w) (J : Type)
    [Fintype J] [DecidableEq J] [Nonempty J] :
    (Fintype.card J * M) * w.pace.ratio (pad X p).bulk (letter X J (JetWidths.long k p)).bulk =
      pitch k M := by
  rw [hp.modes.ratio_left (hp.long.shelf J), mul_div_cancel₀]
  exact (hp.long.shelf J).pos.ne'

/-! ## Scalar band arithmetic -/

namespace Wing

def offset : Wing → Fin k → ℤ
| minus, i => (i : ℕ) - (k.val : ℤ)
| plus, i => (i : ℕ)

def mark (d : Wing) (i : Fin k) (n : ℕ+) : ℤ := d.offset i * n.val

def edge (d : Wing) (M : ℝ) (i : Fin k) : ℝ := pitch k M * d.offset i

def take (n : ℕ+) : Wing → Fin k × Fin n ≃ Fin (k * n : ℕ+)
| minus => finProdFinEquiv.trans Fin.revPerm
| plus => finProdFinEquiv

variable (d : Wing) (i : Fin k) (n : ℕ+)

lemma offset_inj {d g : Wing} {i j : Fin k} (h : d.offset i = g.offset j) :
    d = g ∧ i = j := by
  cases d <;> cases g <;> simp only [offset] at h <;> simp <;> omega

lemma abs_offset : |d.offset i| ≤ k.val := by
  cases d <;> simp only [offset, abs_le] <;> omega

lemma abs_mark : |d.mark i n| ≤ (k * n : ℕ+).val := by
  simpa [mark, abs_mul] using mul_le_mul_of_nonneg_right (d.abs_offset i)
    (by positivity : (0 : ℤ) ≤ n.val)

lemma abs_edge (h : 0 < M) : |d.edge M i| ≤ M := by
  rw [edge, abs_mul, abs_of_pos (pitch_pos k h)]
  calc
    _ ≤ pitch k M * k.val := mul_le_mul_of_nonneg_left (by exact_mod_cast d.abs_offset i)
      (pitch_pos k h).le
    _ = M := pitch_mul ..

lemma tendsto_mark (hp : Span w p (pitch k M)) :
    Tendsto (fun b => w.temp b * (d.mark i (p b) : ℝ)) w.U (𝓝 (d.edge M i)) :=
  (hp.tendsto.mul_const _).congr fun b => by simp [mark]; ring

lemma mode_take (m : Fin n) :
    d.mode (d.take n (i,m)) = d.mark i n + (m : ℕ) := by
  cases d
  · change -(↑(k.val * n.val - (m.val + n.val * i.val + 1)) : ℤ) - 1 = _
    rw [Int.ofNat_sub (show m.val + n.val * i.val + 1 ≤ _ from (finProdFinEquiv (i,m)).isLt)]
    rw [mark, offset]; push_cast; ring
  · change (↑(m.val + n.val * i.val) : ℤ) = _
    rw [mark, offset]; push_cast; ring

lemma jump {d g : Wing} {i j : Fin k} (h : d.offset i < g.offset j) :
    d.mark i n + n.val ≤ g.mark j n := by
  simpa [mark, add_mul] using mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr h)
    (by positivity : (0 : ℤ) ≤ n.val)

/-- Position a slot. -/
def place (d : Wing) (n : ℕ+) (v : J × Fin k) (m : Fin n) :
    J × Fin (k * n : ℕ+) := (v.1, d.take n (v.2,m))

def read (d : Wing) (n : ℕ+) (v : J × Fin k) :
    Matrix (Fin n) (J × Fin (k * n : ℕ+)) ℂ := probe (d.place n v)

end Wing

/-! ## Coordinate cleavage -/

section
variable [Fintype J] [DecidableEq J] [Nonempty J]

def arch (X : ThermalReg w) (p : ι → ℕ+) (d : Wing) (v : J × Fin k) :
    PMat (letter X J (long k p)) (pad X p) :=
  overX X fun b => (d.read (p b) v)ᴴ

lemma arch_star (X : ThermalReg w) (d : Wing) (v : J × Fin k) :
    (fun b => (arch X p d v b)ᴴ) = overX X (fun b => d.read (p b) v) := by
  simp_rw [arch, ← overX_star, conjTranspose_conjTranspose]

private def enter (X : ThermalReg w) (p : ι → ℕ+) (d : Wing) (b : ι) :
    ((J × Fin k) × (pad X p) b) ≃ letter X J (long k p) b where
  toFun q := (q.2.1, d.place (p b) q.1 q.2.2)
  invFun q :=
    let mi := (d.take (k := k) (p b)).symm q.2.2
    ((q.2.1, mi.1), q.1, mi.2)
  left_inv q := by dsimp only [Wing.place]; erw [Equiv.symm_apply_apply]
  right_inv q := by dsimp only [Wing.place]; erw [Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in

private lemma arch_eq (X : ThermalReg w) (d : Wing) (v : J × Fin k) (b : ι) :
    arch X p d v b = (probe fun m => enter X p d b (v,m))ᴴ := by
  ext ⟨x,i⟩ ⟨y,j⟩
  rw [arch, overX, kroneckerMap_apply, one_apply,
    conjTranspose_apply, conjTranspose_apply, Wing.read, probe_apply, probe_apply]
  erw [show (enter X p d b) (v,y,j) = (y,d.place (p b) v j) from rfl]
  split_ifs <;> simp_all

set_option backward.isDefEq.respectTransparency false in

lemma arch_cleave (hp : Span w p (pitch k M)) (X : ThermalReg w) (d : Wing) :
    Cleave (letter X J (long k p)) (fun _ : J × Fin k => pad X p) (arch X p d) where
  peer _ := hp.modes.peer_left (hp.long.shelf J) X
  iso v b := by
    rw [arch_eq, conjTranspose_conjTranspose, probe_mul]
    ext
    simp [probe_apply, one_apply, eq_comm]
  ortho ne b := by
    rw [arch_eq, arch_eq, conjTranspose_conjTranspose, probe_mul]
    ext
    simp [probe_apply, ne.symm]
  sum b := by
    ext q r
    obtain ⟨⟨v,i⟩,rfl⟩ := (enter X p d b).surjective q
    rw [Matrix.sum_apply, Finset.sum_eq_single v]
    · rw [mul_apply, Finset.sum_eq_single i]
      · simp [arch_eq, probe_apply, one_apply]
      · intros j _ hj; simp [arch_eq, probe_apply, hj]
      · simp
    · intros w _ hw; rw [mul_apply]; simp [arch_eq, probe_apply, hw]
    · simp

private def cross (p : ι → ℕ+) (u : J → ℝ) (d : Wing) (v : J × Fin k) (b : ι) :
    Matrix (Fin (p b)) (J × Fin (long k p b)) ℂ :=
  d.read (p b) v * dial (long k p) (fixAt u) d b

omit [Nonempty J] in
private lemma cross_zero (u : J → ℝ) (d : Wing) (v : J × Fin k) (b : ι) (m j)
    (h : j.1 ≠ v.1) : cross p u d v b m j = 0 := by
  rw [cross, Wing.read, probe_mul, submatrix_apply, dial, diagonal_apply_ne]
  exact fun e => h (congr_arg Prod.fst e.symm)

private lemma fare_cross (hp : Span w p (pitch k M)) {u : J → ℝ}
    (hu : ∀ i, |u i| ≤ 1) (d : Wing) (v : J × Fin k) :
    Fare w (cross p u d v) (u v.1 * d.edge M v.2 + pitch k M) := by
  apply (hp.long.shelf J).cheap hp.modes (toll_exp (f := fun b =>
    u v.1 * (d.mark v.2 (p b) : ℝ) + (p b).val) _)
  · apply Eventually.of_forall
    intro b m j
    rw [cross, Wing.read, probe_mul, submatrix_apply, id_eq, dial, diagonal_apply]
    split
    · rw [Complex.norm_exp, Real.exp_le_exp]
      simp [fixAt, Wing.place, -PNat.mul_coe, Wing.mode_take]
      nlinarith [(le_abs_self _).trans (hu v.1), show (0:ℝ) ≤ m.val by positivity,
        show (m.val : ℝ) < (p b).val by exact_mod_cast m.isLt]
    · rw [norm_zero]; positivity
  exact (((d.tendsto_mark v.2 hp).const_mul _).add hp.tendsto).congr fun b => by ring

end

variable [Sound] {W : Env ι} {X : ThermalReg W.thermalScale}

def sluice (M : ℝ) (a : J → Cell W X) (u : J → ℝ) (L : ℝ)
    (d : Wing) (v : J × Fin k) :=
  shift (a v.1) (-L - u v.1 * d.edge M v.2)

variable [Fintype J] [DecidableEq J] [Nonempty J]

section
variable [HasCellAction]

def balk (p : ι → ℕ+) (q : Wing → J × Fin k → Cell W X)
    (d : Wing) : Cell W (letter X J (long k p)) :=
  splice _ (fun v => copies p (q d v)) (arch X p d)

lemma splice_balk (hp : Span W.thermalScale p (pitch k M))
    (q : Wing → J × Fin k → Cell W X) (d : Wing) :
    Splice (balk p q d) (fun v => copies p (q d v)) (arch X p d) :=
  (arch_cleave hp X d).splicing _

/-- The wage is well approximated by freezing on each band. -/
lemma freeze [HasInterchange] (hp : Span W.thermalScale p (pitch k M)) (a : J → Cell W X)
    {u : J → ℝ} (hu : ∀ i, |u i| ≤ 1) (L : ℝ) (d : Wing) :
    Strip (clipped (long k p) a u L d) (balk p (sluice M a u L (k := k)) d)
      (pitch k M) := by
  have h := pushes_clip hp.long a u L d
  have s := splice_balk hp (sluice M a u L) d
  constructor
  · apply h.le
    rw [(s.shift_by _).sends_to_iff]
    intro v
    have f := fare_cross hp (u := -u) (fun i => by simpa using hu i) d v
    have g := (sends_rip hp.long hp f a v.1 (.of_forall (cross_zero _ _ _))).shift (-L)
    rw [Pi.neg_apply, shift_shift] at g
    rw [sluice, ← shift_copies, shift_shift, show
        -L - u v.1 * d.edge M v.2 + pitch k M =
        -u v.1 * d.edge M v.2 + pitch k M + -L by ring]
    have b (b : ι) := congrFun (arch_star (p := p) X d v) b
    simp_rw [b, wage, overX_mul_apply]
    exact g
  · apply (((h.inverse (wage_cancel _ _ _ _)).pulls (wage_cancel' _ _ _ _)).shift _).le
    rw [s.sends_iff]
    intro v
    have g := (sends_sew hp hp.long (fare_cross hp hu d v).conjTranspose a v.1
      (.of_forall fun _ _ _ hj => by rw [conjTranspose_apply, cross_zero _ _ _ _ _ _ hj, star_zero]))
      |>.shift (-L - u v.1 * d.edge M v.2)
    rw [shift_copies, shift_shift, show u v.1 * d.edge M v.2 + pitch k M +
      (-L - u v.1 * d.edge M v.2) = -L + pitch k M by ring] at g
    have b (b : ι) : (dial (long k p) (fixAt u) d b)ᴴ = dial (long k p) (fixAt u) d b := by
      rw [dial, diagonal_conjTranspose]
      congr
      ext
      rw [Pi.star_apply]
      simp [fixAt, ← Complex.exp_conj]
    simp_rw [cross, conjTranspose_mul, b] at g
    simp_rw [wage, arch, overX_mul_apply]
    rw [shift_shift]
    exact g

lemma vol_balk (hp : Span W.thermalScale p (pitch k M))
    (q : Wing → J × Fin k → Cell W X) (d : Wing) :
    (Fintype.card J * M) * vol (balk p q d) =
      pitch k M * ∑ v, vol (q d v) := by
  rw [(splice_balk hp q d).vol_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mass, ← mul_assoc, hp.bankRatio, copies, vol_pack, vol_cellO, add_zero]

lemma vol_sheet {n : ι → ℕ+} (hn : Span W.thermalScale n M) (a : J → Cell W X) :
    (Fintype.card J * M) * vol (sheet n a) = ∑ j, M * vol (a j) := by
  rw [sheet, vol_film, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hn.modes.ratio_left (hn.shelf J), ← mul_assoc, mul_div_cancel₀ _ (hn.shelf J).pos.ne']

lemma vol_sheet_long (hp : Span W.thermalScale p (pitch k M)) (a : J → Cell W X) :
    (Fintype.card J * M) * vol (sheet (long k p) a) =
      pitch k M * ∑ v : J × Fin k, vol (a v.1) := by
  rw [vol_sheet hp.long, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, pitch_mul]

end

/-! ## Accounting -/

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

def sluiceRow (s : MeromorphicJets.Seed S J) (P : J → Port S) (X : ThermalReg w)
    (p : ι → ℕ+) (d : Wing) (v : J × Fin k) :
    PMat (pad X p) (letter X J (long k p)) :=
  fun b => (arch X p d v b)ᴴ * (match d with
    | .minus => 1
    | .plus => graphMat s P X (long k p) b)

variable [HasCellAction]

def Allowed (s : MeromorphicJets.Seed S J) (P : J → Port S) (p : ι → ℕ+)
    (a : J → Cell W X) (q : Wing → J × Fin k → Cell W X)
    (d : Wing) (v : J × Fin k) (r : ℝ) : Prop :=
  ∀ R ≤ page s P (long k p) a,
    (∀ g i, g.offset i < d.offset v.2 →
      Sends R (copies p (q g (v.1,i))) (sluiceRow s P X p g (v.1,i))) →
    leak R (copies p (q d v)) (sluiceRow s P X p d v) ≤ r

variable {s : MeromorphicJets.Seed S J} {P : J → Port S} {a : J → Cell W X}
    {q : Wing → J × Fin k → Cell W X} {b : Wing → J × Fin k → ℝ}

/-- Sequential accounting by actually cropping after each slot. The final
subcell is shown to realize the new constraint; one-sided inclusion
is enough. -/
private lemma debit (hp : Span W.thermalScale p (pitch k M))
    (h : Easy _ _ (graphMat s P X (long k p)))
    (hb : ∀ d v, Allowed s P p a q d v (b d v))
    (I : Finset (Wing × (J × Fin k)))
    (R : Cell W (letter X J (long k p))) (hR : R ≤ page s P (long k p) a)
    (hI : ∀ d v, (d,v) ∉ I → Sends R (copies p (q d v)) (sluiceRow s P X p d v)) :
    (Fintype.card J * M) * (vol R - vol (crop (balk p q .minus) (balk p q .plus)
        (graphMat s P X (long k p)))) ≤
      pitch k M * ∑ x ∈ I, b x.1 x.2 := by
  let f (x : Wing × J × Fin k) := x.1.offset x.2.2
  induction I using Finset.induction_on_min_value f generalizing R with
  | empty =>
    rw [Finset.sum_empty, mul_zero]
    apply mul_nonpos_of_nonneg_of_nonpos (hp.long.shelf J).pos.le
    apply sub_nonpos.mpr
    apply vol_mono
    rw [h.le_crop, (splice_balk hp q _).ge_iff, (splice_balk hp q _).sends_to_iff]
    exact ⟨fun v => (hI .minus v (by simp)).congr fun _ => Matrix.mul_one _,
      fun v => hI .plus v (by simp)⟩
  | insert x I hx hmin ih =>
    obtain ⟨d,v⟩ := x
    have e : Easy _ _ (sluiceRow s P X p d v) := by
      have f := (arch_cleave hp X d).easy' v
      cases d
      · exact f.mul Easy.one
      · exact f.mul h
    rw [Finset.sum_insert hx, mul_add,
      ← sub_add_sub_cancel (vol R) (vol (crop R (copies p (q d v)) (sluiceRow s P X p d v))), mul_add]
    refine add_le_add ?_ (ih _ ((e.crop_le ..).trans hR) ?_)
    · rw [← mass_self R, ← mass_self (crop ..), ← e.dLeak_crop _ _ (Pace.fits_refl _ _),
        dLeak, ← mul_assoc, hp.bankRatio]
      refine mul_le_mul_of_nonneg_left (hb d v _ hR ?_) hp.pos.le
      intro g i hi
      apply hI
      intro hin
      rw [Finset.mem_insert] at hin
      exact hi.not_ge (hin.elim (fun e => (congrArg f e).ge)
        (hmin _))
    · intro g i hi
      by_cases hgi : (g,i) = (d,v)
      · cases hgi; exact e.crop_sends ..
      exact (hI g i (by simp only [Finset.mem_insert]; tauto)).mono (e.crop_le ..) le_rfl

omit [Sound] [HasCellAction] in
lemma wing_sum (f : Wing → ℝ) : ∑ d, f d = f .minus + f .plus := by
  rw [show (Finset.univ : Finset Wing) = { .minus, .plus } by ext d; cases d <;> simp]
  simp

/-- Preliminary secant estimate from band budgets.
The total charge per band includes the free (pre-constraint)
negative-mode volume correction. Plus small total error from freezing. -/
theorem bank [HasInterchange] (hp : Span W.thermalScale p (pitch k M)) (h : MeromorphicJets.Current s P)
    {c : J → Cell W X} {u : J → ℝ} (hu : ∀ i, |u i| ≤ 1) {L : ℝ}
    (hb : ∀ d v, Allowed s P p a (sluice M c u L) d v
      (b d v - (if d = .minus then vol (sluice M c u L d v) - vol (a v.1) else 0))) :
    tally s (widen P u) (long k p) M c - tally s P (long k p) M a ≤
      2 * Real.pi * (pitch k M * (∑ d, ∑ v, b d v) + 2 * (Fintype.card J * M) * pitch k M) := by
  have r := records_of_current h X hp.long
  have f := freeze hp c hu L
  have w := (hp.long.shelf J).pos.le
  have cf := vol_mono (r.easy.crop_mono (f .minus).2 (f .plus).2)
  have vf := vol_mono (f .minus).1
  rw [r.easy.crop_shift, vol_shift] at cf
  rw [vol_shift] at vf
  have g := debit hp r.easy hb Finset.univ _ le_rfl (by simp)
  rw [Fintype.sum_prod_type, wing_sum] at g
  simp only [reduceCtorEq, ↓reduceIte, sub_zero, Finset.sum_sub_distrib] at g
  rw [r.widen_eq c u L, r.negative]
  rw [← mul_sub, mul_assoc (2 * Real.pi), wing_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linear_combination g +
    (mul_le_mul_of_nonneg_left cf w) + (mul_le_mul_of_nonneg_left vf w) +
    (vol_balk hp (sluice M c u L) .minus) - (vol_sheet_long hp a)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths
