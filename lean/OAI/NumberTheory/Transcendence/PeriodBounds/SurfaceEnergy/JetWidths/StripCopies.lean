module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.Width
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.DirectSums


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice CAT Circuit Filter JetCost
open scoped Topology Kronecker

open Matrix LatticeAction

variable {ι : Type}

/-! ## Strip estimates -/

section
variable [Sound] {W : Env ι} {A B : ThermalReg W.thermalScale}
  {x : Cell W A} {y : Cell W B} {P : PMat B A} {R : ℝ}

lemma sends_strip (hx : Strip x (cellO W A) R) (hy : Strip y (cellO W B) R)
    (p : ComparableDims W.thermalScale A B) {r : ℝ} (hr : r ≤ -(2 * R))
    (h : Fare W.thermalScale P r) : Sends x y P :=
  ((Sends.origin p h).shift R).mono hx.1 (by
    rw [shift_shift]
    exact (shift_mono_right _ (show _ ≤ -R by linarith)).trans hy.lower)

lemma crop_strip (hx : Strip x (cellO W A) R) (hy : Strip y (cellO W B) R)
    (p : ComparableDims W.thermalScale A B) (h : Fare W.thermalScale P 0) :
    Strip (crop x y P) (cellO W A) R :=
  let e := Easy.of p h
  ⟨(e.crop_le ..).trans hx.1, shift_neg_le_iff.mp (e.le_crop.mpr
    ⟨hx.lower, ((Sends.origin_zero p h).shift (-R)).post hy.lower⟩)⟩

lemma spill_strip (hx : Strip x (cellO W A) R) (hy : Strip y (cellO W B) R)
    (p : ComparableDims W.thermalScale A B) (h : Fare W.thermalScale P 0) :
    Strip (spill x y P) (cellO W B) R :=
  let e := Easy.of p h
  ⟨e.spill_le.mpr ⟨((Sends.origin_zero p h).shift R).pre hx.1,hy.1⟩,
    hy.2.trans (shift_mono_left _ (e.le_spill ..))⟩

end

/-! ## Copies -/

variable {n m p : ι → ℕ+} {M L r R : ℝ}

section
variable [Sound] [HasCellAction] {W : Env ι} {X : ThermalReg W.thermalScale}

lemma shift_copies (p : ι → ℕ+) (x : Cell W X) (r : ℝ) :
    shift (copies p x) r = copies p (shift x r) :=
  (shift_pack ..).symm

lemma copies_origin (p : ι → ℕ+) (X : ThermalReg W.thermalScale) :
    copies p (cellO W X) = cellO W _ :=
  ((HasCellAction.wired W).base_pair ..).symm

lemma copies_mono (p : ι → ℕ+) : Monotone (copies p (X := X)) :=
  fun _ _ h => le_pack h le_rfl

lemma copies_strip (p : ι → ℕ+) {x : Cell W X} (h : Strip x (cellO W X) R) :
    Strip (copies p x) (cellO W _) R := by
  rw [← copies_origin]
  exact (strip_pack_right ..).mpr h

lemma copies_gap (p : ι → ℕ+) (x y : Cell W X) :
    gap (copies p x) (copies p y) = gap x y := gap_pack_right ..

lemma sends_copies [HasInterchange] (hn : Span W.thermalScale n M) (hm : Span W.thermalScale m L)
    {P : PMat (pmodes W.thermalScale m) (pmodes W.thermalScale n)} (h : Fare W.thermalScale P r)
    (x : Cell W X) :
    Sends (copies n x) (shift (copies m x) r) (overX X P) := by
  unfold copies
  rw [← pack_shift]
  exact (Sends.origin (hn.modes.peer hm.modes) h).pack_right _

end

/-! ## Sheets and their blocks -/

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]

section
variable [Sound] [HasCellAction] {W : Env ι} {X : ThermalReg W.thermalScale}

lemma splice_sheet (n : ι → ℕ+) (a : J → Cell W X) :
    Splice (sheet n a) (fun j => copies n (a j)) (striplet X _) := splice_film ..

lemma shift_sheet (n : ι → ℕ+) (a : J → Cell W X) (r : ℝ) :
    shift (sheet n a) r = sheet n (fun j => shift (a j) r) :=
  (film_shift ..).symm

lemma sheet_mono (n : ι → ℕ+) : Monotone (sheet n (J := J) (X := X)) :=
  fun _ _ h => (splice_sheet ..).mono (splice_sheet ..) (fun j => copies_mono _ (h j))

lemma sheet_strip (n : ι → ℕ+) {a : J → Cell W X} (h : ∀ j, Strip (a j) (cellO W X) R) :
    Strip (sheet n a) (cellO W _) R := by
  rw [← film_origin]
  exact (strip_film ..).mpr h

lemma sheet_gap (hn : Span W.thermalScale n M) (a b : J → Cell W X) :
    (Fintype.card J * M) * gap (sheet n a) (sheet n b) =
      M * ∑ j, gap (a j) (b j) := by
  rw [(splice_sheet ..).gap_eq (splice_sheet ..), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [copies_gap, show W.ratio _ _ = _ from hn.modes.ratio_left (hn.shelf J) X,
    ← mul_assoc, mul_div_cancel₀ _ (hn.shelf J).pos.ne']

variable {a a' : J → Cell W X}

lemma sends_from_sheet {A : ThermalReg W.thermalScale} {z : Cell W (X ◇ A)}
    {P : PMat A (shelf W.thermalScale J n)}
    (h : ∀ j, Sends (copies n (a j)) z
      (overX X (fun b => (P b).submatrix id (Prod.mk j)))) :
    Sends (sheet n a) z (overX X P) :=
  (splice_sheet ..).sends_iff.mpr fun j =>
    (h j).congr fun b => (mul_striplet X (pmodes W.thermalScale n) j b (overX X P b)).symm

lemma sends_to_sheet {A : ThermalReg W.thermalScale} {z : Cell W (X ◇ A)}
    {P : PMat (shelf W.thermalScale J n) A}
    (h : ∀ j, Sends z (copies n (a j))
      (overX X (fun b => (P b).submatrix (Prod.mk j) id))) :
    Sends z (sheet n a) (overX X P) :=
  (splice_sheet ..).sends_to_iff.mpr fun j =>
    (h j).congr fun b => (striplet_star_mul X (pmodes W.thermalScale n) j b (overX X P b)).symm

omit [HasCellAction] in
lemma sends_zero_over {A B : ThermalReg W.thermalScale}
    {x : Cell W (X ◇ A)} {y : Cell W (X ◇ B)} (p : ComparableDims W.thermalScale A B)
    {P : PMat B A} (h : ∀ᶠ b in W.U, ∀ i j, P b i j = 0) :
    Sends x y (overX X P) := by
  refine (Sends.zero _ _ ((ComparableDims.refl _).prod p)).congr' ?_
  filter_upwards [h] with b hb
  ext ⟨_,_⟩ ⟨_,_⟩
  exact ((congrArg (_ * ·) (hb _ _)).trans (mul_zero _)).symm
variable [HasInterchange]

lemma sends_rip (hn : Span W.thermalScale n M) (hp : Span W.thermalScale p L)
    {P : PMat (pmodes W.thermalScale p) (shelf W.thermalScale J n)}
    (h : Fare W.thermalScale P r)
    (a : J → Cell W X) (i : J) (hi : ∀ᶠ b in W.U, ∀ k j, j.1 ≠ i → P b k j = 0) :
    Sends (sheet n a) (shift (copies p (a i)) r) (overX X P) := by
  refine sends_from_sheet fun j => ?_
  obtain rfl | hj := eq_or_ne j i
  · exact sends_copies hn hp
      (h.submatrix (fun _ => Function.injective_id) (fun _ => Prod.mk_right_injective _)) _
  · exact sends_zero_over (hn.modes.peer hp.modes) (hi.mono fun _ hb _ _ => hb _ _ hj)

lemma sends_sew (hp : Span W.thermalScale p L) (hn : Span W.thermalScale n M)
    {P : PMat (shelf W.thermalScale J n) (pmodes W.thermalScale p)}
    (h : Fare W.thermalScale P r)
    (a : J → Cell W X) (i : J) (hi : ∀ᶠ b in W.U, ∀ j k, j.1 ≠ i → P b j k = 0) :
    Sends (copies p (a i)) (shift (sheet n a) r) (overX X P) := by
  rw [shift_sheet]
  refine sends_to_sheet fun j => ?_
  rw [← shift_copies]
  obtain rfl | hj := eq_or_ne j i
  · exact sends_copies hp hn
      (h.submatrix (fun _ => Prod.mk_right_injective _) (fun _ => Function.injective_id)) _
  · exact sends_zero_over (hp.modes.peer hn.modes) (hi.mono fun _ hb _ _ => hb _ _ hj)

lemma sends_sheets (hn : Span W.thermalScale n M) (hm : Span W.thermalScale m L)
    {P : PMat (shelf W.thermalScale J m) (shelf W.thermalScale J n)}
    (h : Fare W.thermalScale P r)
    (a : J → Cell W X) (hi : ∀ᶠ b in W.U, ∀ i j, i.1 ≠ j.1 → P b i j = 0) :
    Sends (sheet n a) (shift (sheet m a) r) (overX X P) :=
  sends_from_sheet fun j => sends_sew hn hm
    (h.submatrix (fun _ => Function.injective_id) (fun _ => Prod.mk_right_injective _)) a j
    (hi.mono fun _ hb i k => hb i (j,k))

end

/-! ## Fixed graph -/

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {s : MeromorphicJets.Seed S J} {P : J → Port S}

section
variable [Sound] [HasCellAction] {W : Env ι} {X : ThermalReg W.thermalScale}

namespace Decay

lemma page_strip (h : Decay s P r) (n : ι → ℕ+) {a : J → Cell W X}
    (ha : ∀ j, Strip (a j) (cellO W X) R) :
    Strip (page s P n a) (cellO W _) R :=
  crop_strip (sheet_strip _ ha) (sheet_strip _ ha) (.refl _) (h.fare X n)

lemma tally_neg (h : Decay s P r) (n : ι → ℕ+) (M : ℝ) (a : J → Cell W X) :
    tally s P n M a = 2 * Real.pi * (Fintype.card J * M) *
      (vol (sheet n a) - vol (page s P n a)) := by
  rw [tally, (h.easy X n).leak_crop, Pace.ratio_self, one_mul]
  rfl

lemma tally_nonneg (h : Decay s P r) (n : ι → ℕ+) (hM : 0 ≤ M) (a : J → Cell W X) :
    0 ≤ tally s P n M a :=
  mul_nonneg (by positivity) ((h.easy X n).leak_nonneg ..)

lemma tally_const [HasInterchange] (h : Decay s P r) (n : ι → ℕ+) (M : ℝ) (x : Cell W X) :
    tally s P n M (fun _ => x) = 0 := by
  rw [tally, mul_eq_zero, (h.easy X n).leak_zero_iff, sheet, film_const]
  have f := Sends.origin_zero (W := W) (X := shelf W.thermalScale J n) (.refl _) (h.fare_curve _ n n)
  exact .inr (f.pack_right x)

lemma tally_gap (h : Decay s P r) (hn : Span W.thermalScale n M) (a b : J → Cell W X) :
    tally s P n M a - tally s P n M b ≤
      2 * Real.pi * (M * ∑ i, (gap (a i) (b i) + gap (b i) (a i))) := by
  have hm := hn.pos
  have k := (h.easy X n).leak_change (sheet n a) (sheet n b) (sheet n a) (sheet n b)
  rw [Pace.ratio_self, one_mul, add_assoc, ← sub_le_iff_le_add'] at k
  rw [tally, tally, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left k (by positivity)).trans_eq ?_
  rw [mul_assoc (2 * _), mul_add (↑(Fintype.card J) * M), sheet_gap hn, sheet_gap hn,
    ← mul_add, ← Finset.sum_add_distrib]

lemma tally_lip (h : Decay s P r) (hn : Span W.thermalScale n M) (a b : J → Cell W X) :
    |tally s P n M a - tally s P n M b| ≤
      4 * Real.pi * M * ∑ i, dist (a i) (b i) := by
  have hm := hn.pos
  suffices f : ∀ (a b : J → Cell W X), tally s P n M a - tally s P n M b ≤
      4 * Real.pi * M * ∑ i, dist (a i) (b i) by
    rw [abs_sub_le_iff]
    exact ⟨f a b, by simpa only [dist_comm] using f b a⟩
  intro a b
  apply (h.tally_gap hn a b).trans
  calc
    _ ≤ 2 * Real.pi * (M * ∑ i, (dist (a i) (b i) + dist (b i) (a i))) := by
      gcongr <;> exact gap_le_dist ..
    _ = _ := by simp only [Finset.sum_add_distrib, dist_comm]; ring

lemma tally_continuous (h : Decay s P r) (hn : Span W.thermalScale n M) :
    Continuous (tally s P n M (X := X)) := by
  have hm := hn.pos
  refine (LipschitzWith.of_dist_le_mul
    (K := ⟨4 * Real.pi * M * Fintype.card J, by positivity⟩) ?_).continuous
  intro a b
  rw [Real.dist_eq]
  apply (h.tally_lip hn ..).trans
  change _ ≤ 4 * Real.pi * M * Fintype.card J * _
  rw [mul_assoc _ (↑(Fintype.card J) : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => dist_le_pi_dist a b i)

end Decay
end

/-! ## Cutoff stability -/

-- Rectangular identity; compare `Shared.JetMat`, `Schanuel.Window.Coordinates`.
private def resize (n m : ι → ℕ+) (b : ι) :
    Matrix (J × Fin (m b)) (J × Fin (n b)) ℂ :=
  .of fun i j => if i.1 = j.1 ∧ i.2.val = j.2.val then 1 else 0

section
omit [Nonempty J]

private lemma resize_mul {α : Type} (b : ι) (A : Matrix (J × Fin (n b)) α ℂ)
    (i : J × Fin (m b)) (j : α) :
    (resize (J := J) n m b * A) i j =
      if h : i.2.val < (n b).val then A (i.1,⟨_,h⟩) j else 0 := by
  simp only [Matrix.mul_apply, resize, of_apply, ite_mul, one_mul, zero_mul]
  split
  · rename_i h
    rw [Finset.sum_eq_single (i.1,⟨_,h⟩)]
    · exact ite_eq_left ⟨rfl,rfl⟩
    · exact fun k _ hk => ite_eq_right (fun e => hk (Prod.ext e.1.symm (Fin.ext e.2.symm)))
    · simp
  · rename_i h
    exact Finset.sum_eq_zero fun k _ => ite_eq_right (fun e => h (e.2.trans_lt k.2.isLt))

private lemma mul_resize {α : Type} (b : ι) (A : Matrix α (J × Fin (n b)) ℂ)
    (i : α) (j : J × Fin (m b)) :
    (A * resize (J := J) m n b) i j =
      if h : j.2.val < (n b).val then A i (j.1,⟨_,h⟩) else 0 := by
  have e : (resize (J := J) m n b)ᵀ = resize n m b := by
    ext
    simp [resize, eq_comm]
  change (A * _)ᵀ j i = _
  rw [transpose_mul, e, resize_mul]
  rfl

private lemma reassemble (s : MeromorphicJets.Seed S J) (P : J → Port S)
    (n m : ι → ℕ+) (b : ι) :
    curve s P n n b = resize (J := J) m n b * (curve s P m m b * resize (J := J) n m b)
      + curveTail s P n m b := by
  ext i j
  rw [curveTail, Matrix.add_apply, of_apply, resize_mul]
  split
  · rename_i hi
    rw [mul_resize]
    split
    · rw [ite_eq_left (by constructor <;> assumption), add_zero]
      rfl
    · rename_i hj
      rw [ite_eq_right (fun h => hj h.2), zero_add]
  · rename_i hi
    rw [ite_eq_right (fun h => hi h.1), zero_add]

end

variable [Sound] {W : Env ι}

lemma leak_via {A B C D : ThermalReg W.thermalScale}
    {P : PMat B A} {Q : PMat C B} {T : PMat D C}
    (hP : Easy A B P) (hQ : Easy B C Q) (hT : Easy C D T)
    {x : Cell W A} {y : Cell W B} {z : Cell W C} {t : Cell W D}
    (h : Sends x y P) (k : Sends z t T) :
    leak x t (fun b => T b * (Q b * P b)) ≤ dLeak D.bulk y z Q := by
  have s := (hQ.mul hP).leak_mul hT x z t
  rw [hT.leak_zero_iff.mpr k, add_zero] at s
  exact s.trans ((hP.dLeak_mul hQ x y z hT.peer.fits).trans_eq
    (by rw [hP.dLeak_zero h, zero_add]))

variable [HasCellAction] [HasInterchange] {X : ThermalReg W.thermalScale}

private lemma resize_good (hn : Span W.thermalScale n M) (hm : Span W.thermalScale m L)
    (a : J → Cell W X) :
    Easy (letter X J n) (letter X J m) (overX X (resize n m)) ∧
      Sends (sheet n a) (sheet m a) (overX X (resize n m)) := by
  have hf : Fare W.thermalScale (resize (J := J) n m) 0 := by
    refine (hn.shelf J).cheap (hm.shelf J) (Toll.const 1) (.of_forall fun _ _ _ => ?_)
    rw [resize, of_apply]
    split <;> simp
  refine ⟨(hn.shelf J).easy_over (hm.shelf J) X hf, ?_⟩
  simpa only [shift_zero] using sends_sheets hn hm hf a (.of_forall fun _ _ _ hij =>
    ite_eq_right fun h => hij h.1)

lemma Decay.tally_le (h : Decay s P r) (hn : Span W.thermalScale n M) (hm : Span W.thermalScale m L)
    (hL : 2 * R ≤ r * L) {a : J → Cell W X} (ha : ∀ j, Strip (a j) (cellO W X) R) :
    tally s P n M a ≤ tally s P m L a := by
  let U := overX X (resize (J := J) n m)
  let V := overX X (resize (J := J) m n)
  let T := overX X (curveTail s P n m)
  obtain ⟨hU, u⟩ := resize_good hn hm a
  obtain ⟨hV, v⟩ := resize_good hm hn a
  have k := h.easy X m
  have f := fare_overX X (h.tail hn hm)
  have hT : Easy (letter X J n) (letter X J n) T := .of (.refl _) f
  have t := sends_strip (sheet_strip n ha) (sheet_strip n ha) (.refl _)
    (by linarith) f
  have e : graphMat s P X n = (fun b => V b * (graphMat s P X m b * U b)) + T := by
    unfold V U T graphMat
    simp only [overX_mul_apply, ← overX_add]
    exact congrArg _ (funext (reassemble s P n m))
  have g := (hV.mul (k.mul hU)).leak_add hT (sheet n a) (sheet n a)
  rw [← e, hT.leak_zero_iff.mpr t, add_zero] at g
  have g' := g.trans (leak_via hU k hV u v)
  rw [dLeak, show W.ratio _ _ = _ from (hm.shelf J).ratio_left (hn.shelf J) X] at g'
  rw [tally, tally]
  have pos := (hn.shelf J).pos
  refine (mul_le_mul_of_nonneg_left g' (by positivity)).trans_eq ?_
  rw [← mul_assoc, mul_assoc (2 * _), mul_div_cancel₀ _ pos.ne']

lemma Decay.tally_eq (h : Decay s P r) (hn : Span W.thermalScale n M) (hm : Span W.thermalScale m L)
    (hM : 2 * R ≤ r * M) (hL : 2 * R ≤ r * L)
    {a : J → Cell W X} (ha : ∀ j, Strip (a j) (cellO W X) R) :
    tally s P n M a = tally s P m L a :=
  (h.tally_le hn hm hL ha).antisymm (h.tally_le hm hn hM ha)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths
