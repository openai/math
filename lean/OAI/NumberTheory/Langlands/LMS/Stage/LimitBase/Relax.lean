module

public import OAI.NumberTheory.Langlands.LMS.Stage.LimitBase.Envelope
import OAI.NumberTheory.Langlands.BT.LimitComplete
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.Geometry.Langlands.BTDilations

/-! # Limit properties of the relaxed degree -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage.LimitBase
open _root_.Filter Topology

variable {ι : Type*} {U : Ultrafilter ι}

structure Read (U : Ultrafilter ι) (x : ι → EReal) (X : EReal) : Prop where
  lim : Tendsto x U (𝓝 X)
  finite : X ≠ ⊤

lemma read_coe {x : ι → ℝ} {X} (h : Tendsto x U (𝓝 X)) : Read U (fun i => x i) X :=
  ⟨EReal.tendsto_coe.mpr h, EReal.coe_ne_top _⟩

lemma Read.add {x y X Y} (h : Read U x X) (k : Read U y Y) :
    Read U (fun i => x i + y i) (X + Y) :=
  ⟨(EReal.continuousAt_add (p := (X,Y)) (.inl h.finite) (.inr k.finite)).tendsto.comp
    (h.lim.prodMk_nhds k.lim), EReal.add_ne_top h.finite k.finite⟩

lemma Read.scale {x X} (h : Read U x X)
    {t : ι → ℝ} {T} (k : Tendsto t U (𝓝 T)) (pos : 0 < T) :
    Read U (fun i => ↑(t i) * x i) (↑T * X) := by
  have p := EReal.coe_pos.mpr pos
  have lo := EReal.coe_ne_bot T
  have hi := EReal.coe_ne_top T
  exact ⟨EReal.Tendsto.mul (read_coe k).lim h.lim (.inl p.ne') (.inl p.ne') (.inl lo) (.inl hi),
    (EReal.mul_ne_top ..).mpr ⟨.inl lo, .inl p.le, .inl hi, .inr h.finite⟩⟩

variable {C : ι → Ac} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
  {D : Ac} [Tensor D] [Rows D] {V : Type*} {n : V → ℝ}
  {R : Row.Limit U C D} {S : ∀ i, Stage (C i) n} (P : LimitBase R S)
  {A B : Row D} {a : ∀ i, Row (C i)}

lemma val_finite (X : P.G A) : P.val X ≠ ⊤ :=
  ((P.val_nonpos X).trans_lt (by simp)).ne

lemma upper {ha : R.Rep a A} {x X} (hx : (P.gen.row ha).Rep x X) :
    ∃ d, d ≤ P.val X ∧ Read U (fun i => (S i).ht.d (x i)) d := by
  obtain ⟨d, le, lim⟩ := P.get_limit hx
  exact ⟨d, le, lim, (le.trans_lt (lt_top_iff_ne_top.mpr (P.val_finite X))).ne⟩

lemma val_zero (A) : P.val (0 : P.G A) = 0 := by
  obtain ⟨a, ha⟩ := R.surj A
  refine (P.val_nonpos _).antisymm (P.le_val (P.gen.row ha).rep_zero ?_)
  simpa only [Height.d_zero] using (tendsto_const_nhds (x := (0:EReal)) (f := (U : Filter ι)))

variable [(UFrame.mk U).CI]

lemma realize (ha : R.Rep a A) (X : P.G A) :
    ∃ x, (P.gen.row ha).Strong x X ∧ Read U (fun i => (S i).ht.d (x i)) (P.val X) := by
  obtain ⟨x, hx, lim⟩ := P.attain ha X
  exact ⟨x, hx, lim, P.val_finite _⟩

lemma val_shift (X : P.G A) (t : ℝ) : P.val (shift X t) = P.val X := by
  have le (X : P.G A) (s : ℝ) : P.val X ≤ P.val (shift X s) := by
    obtain ⟨a, ha⟩ := R.surj A
    obtain ⟨x, hx, lim⟩ := P.attain ha X
    apply P.le_val ((P.gen.row ha).rep_shift hx.rep s)
    exact lim.congr fun i => by simp [(S i).ht.d_shift, (S i).neutral.top_zero]
  apply le_antisymm _ (le X t)
  simpa only [shift_shift, add_neg_cancel, shift_zero] using le (shift X t) (-t)

private lemma le_act (X : P.G A) (e : A.Iso B) : P.val X ≤ P.val (P.G.act e X) := by
  obtain ⟨a, ha⟩ := R.surj A
  obtain ⟨x, hx, lim⟩ := P.attain ha X
  obtain ⟨b, hb, f, hf⟩ := R.exists_iso ha e
  exact P.le_val (P.gen.rep_act hb hx.rep e f hf) (lim.congr fun i => ((S i).ht.d_act ..).symm)

lemma val_act (e : A.Iso B) (X : P.G A) : P.val (P.G.act e X) = P.val X := by
  apply le_antisymm _ (P.le_act X e)
  simpa using P.le_act (P.G.act e X) e.symm

lemma le_mul (X : P.G A) (Y : P.G B) : P.val X + P.val Y ≤ P.val (P.G.mul X Y) := by
  obtain ⟨a, ha⟩ := R.surj A
  obtain ⟨b, hb⟩ := R.surj B
  obtain ⟨x, hx, dx⟩ := P.realize ha X
  obtain ⟨y, hy, dy⟩ := P.realize hb Y
  obtain ⟨d, le, lim⟩ := P.get_limit (P.gen.rep_mul hx.rep hy.rep)
  refine le_trans (le_of_tendsto_of_tendsto' (dx.add dy).lim lim fun i => ?_) le
  simpa [(S i).neutral.top_zero] using (S i).ht.le_d_mul (x i) (y i)

lemma val_dilate [P.G.Cone]
    (rep : ∀ {a} {ha : R.Rep a A} {x X}, (P.gen.row ha).Strong x X → ∀ {s : ℝ}, 0 < s →
      (P.gen.row ha).Rep (fun i => dilate s (x i)) (dilate s X))
    (X : P.G A) {t : ℝ} (ht : 0 ≤ t) :
    P.val (dilate t X) = ↑t * P.val X := by
  rcases ht.eq_or_lt with e|pos
  · subst t; simp [P.val_zero]
  have dir (X : P.G A) {s : ℝ} (hs : 0 < s) : ↑s * P.val X ≤ P.val (dilate s X) := by
    obtain ⟨a, ha⟩ := R.surj A
    obtain ⟨x, hx, dx⟩ := P.realize ha X
    exact P.le_val (rep hx hs) ((dx.scale tendsto_const_nhds hs).lim.congr
      fun i => ((S i).ht.d_dilate _ hs.le).symm)
  apply le_antisymm _ (dir X pos)
  have hi := inv_pos.mpr pos
  have := mul_le_mul_of_nonneg_left (dir (dilate t X) hi) (EReal.coe_pos.mpr pos).le
  rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ pos.ne', EReal.coe_one, one_mul,
    dilate_dilate _ hi.le ht, inv_mul_cancel₀ pos.ne', one_dilate] at this

lemma ref_supermod
    {f : ∀ i, (S i).G (a i) → ℝ} {F : P.G A → ℝ}
    (ha : R.Rep a A)
    (conv : ∀ {x X}, (P.gen.row ha).Strong x X → Tendsto (fun i => f i (x i)) U (𝓝 (F X)))
    (supm : ∀ i, Supermodular (fun z => (S i).ht.d z + ↑(f i z))) :
    Supermodular (fun X => P.val X + ↑(F X)) := by
  intro X Y
  obtain ⟨x, hx, dx⟩ := P.realize ha X
  obtain ⟨y, hy, dy⟩ := P.realize ha Y
  have hu := hx.sup hy
  have hv := hx.inf hy
  obtain ⟨du, lu, cu⟩ := P.upper hu.rep
  obtain ⟨dv, lv, cv⟩ := P.upper hv.rep
  have lim := le_of_tendsto_of_tendsto'
    ((dx.add (read_coe (conv hx))).add (dy.add (read_coe (conv hy)))).lim
    ((cu.add (read_coe (conv hu))).add (cv.add (read_coe (conv hv)))).lim
    fun i => supm i (x i) (y i)
  exact lim.trans (add_le_add (add_le_add lu le_rfl) (add_le_add lv le_rfl))

end OAI.NumberTheory.Langlands.LMS.Stage.LimitBase
