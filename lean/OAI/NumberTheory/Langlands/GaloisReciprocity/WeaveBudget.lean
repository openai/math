module

public import OAI.NumberTheory.Langlands.Weave
public import OAI.NumberTheory.Langlands.GaloisReciprocity.FrameBasic

/-!
# Weaving budgeted glyphs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Blend Filter

variable {ι : Type} {R : ι → Arith} {S : Arith} {P : ∀ i, PrimePlaces (R i)} {Q : PrimePlaces S}
  {M : Loom P Q} {w : Warp M} {L : ℝ} {t : Terrain}
  {T : ∀ i, ETape (P i) L} {V : ETape Q L} {p : t.good}

namespace Glyph

lemma allowance_le (B : Box L) (z) {r c K m : ℝ} (hr : 0 ≤ r) (h : r ≤ K) (hm : 0 ≤ m) :
    allowance z B r c m ≤ budget B K |c| := by
  have g : 0 ≤ shift B := mul_nonneg (mul_nonneg (by norm_num) B.pos.le) B.band.lower_pos.le
  have : allowance z B r c m ≤ budget B r c := by
    cases z
    · exact sub_le_self _ (mul_nonneg g hm)
    · exact le_rfl
  refine this.trans ?_
  unfold budget
  gcongr
  · exact B.band.lower_pos.le
  · exact le_abs_self _

lemma lens_allowance (z : Zone) (B : Box L) (c : ℝ) {r m : ι → ℝ} {r' m'}
    (hr : M.mix.has (fun i => r i * M.lens.b) r') (hm : M.mix.has m m') :
    M.mix.has (fun i => allowance z (M.lens.box B) (r i) c (m i))
      (allowance z B r' c m' * M.lens.k) := by
  have hb : M.mix.has (fun i => budget (M.lens.box B) (r i) c) (budget B r' c * M.lens.k) := by
    unfold budget
    refine ((((hr.mul' c).mul (B.age ^ 2)).mul B.band.lower).mul M.lens.k).congr' ?_
    intro i
    rw [M.lens.k_eq, Lens.age, M.lens.width_eq, Lens.band_box, Lens.lower]
    ring
  cases z
  · simp only [allowance, sub_mul]
    apply hb.sub
    refine ((hm.mul' (shift B)).mul M.lens.k).congr' ?_
    intro i
    unfold shift
    rw [M.lens.k_eq, Lens.age, M.lens.width_eq, Lens.band_box, Lens.lower]
    ring
  · exact hb

end Glyph

variable {e : M.Route T V} {x : ∀ i, Glyph t (T i)} {y : Glyph t V}
  {r : ι → ℝ} {r' K : ℝ}

/-- Pick approximants across the family at one slot. -/
private lemma approx {z : Zone} {ε c} (hK : ∀ᶠ i in M.mix.support, r i ∈ Set.Icc 0 K)
    (hc : ∀ᶠ i in M.mix.support, (x i).Pays z (r i) ε c)
    (B : t.Frame L) (hB : B.val.band.len = t.L) (s : ℝ) (hs : s = z.atWidth B) :
    ∃ (a : ∀ i, ((T i).S B s).Cut) (d : ℝ),
      ∀ᶠ i in M.mix.support,
        dist (x i B s) (a i) ≤ ε * r i * B.val.age ∧
        ↑(-Glyph.allowance z B.val (r i) c (rk (a i))) ≤ ((T i).S B s).d (a i) ∧
        d ≤ ((T i).S B s).d (a i) := by
  subst s
  choose! a ha using fun i (hi : (x i).Pays z (r i) ε c) => hi B hB
  refine ⟨a, -Glyph.budget B.val K |c|, ?_⟩
  filter_upwards [hc, hK] with i hi hk
  obtain ⟨hd,he⟩ := ha i hi
  have hm : ↑(-Glyph.allowance z B.val (r i) c (rk (a i))) ≤ ((T i).S B _).d (a i) := by
    rw [EReal.coe_neg, EReal.neg_le]
    exact he
  refine ⟨hd,hm,le_trans (EReal.coe_le_coe_iff.mpr ?_) hm⟩
  exact neg_le_neg (Glyph.allowance_le _ _ hk.1 hk.2 ((R i).rank_nonneg _))

lemma Weaves.pays (h : w.Good) (g : Weaves w e x y) {z : Zone} {ε c}
    (hr : M.mix.has (fun i => r i * M.lens.b) r')
    (hK : ∀ᶠ i in M.mix.support, r i ∈ Set.Icc 0 K)
    (hc : ∀ᶠ i in M.mix.support, (x i).Pays z (r i) ε c) :
    y.Pays z r' ε c := by
  intro B hB
  let s := z.atWidth B
  have hs : M.lens.width s = z.atWidth (M.lens.frame B) := by
    cases z
    · exact M.lens.width_zero
    · rfl
  obtain ⟨a,d,ha⟩ := approx hK hc (M.lens.frame B) ((M.lens.len _).trans hB) _ hs
  obtain ⟨b,hb⟩ := h.tight (e.slot B s) (M.tight_of_d a (ha.mono fun i hi => hi.2.2))
  refine ⟨b, (h.dist (g B s) hb).le ((hr.mul' ε).mul B.val.age) ?_, ?_⟩
  · filter_upwards [ha] with i hi
    refine hi.1.trans_eq ?_
    change _ * M.lens.width _ = _
    rw [M.lens.width_eq]
    ring
  · rw [EReal.neg_le, ← EReal.coe_neg]
    refine h.cut_le hb (f := fun i => -Glyph.allowance z _ (r i) c (rk (a i))) ?_
      (ha.mono fun i hi => hi.2.1)
    rw [neg_mul]
    exact (Glyph.lens_allowance _ _ _ hr (h.rank hb)).neg

/-- Uniform approximability over the family, eventually for each ε. -/
def Budgeted (M : Loom P Q) (x : ∀ i, Glyph t (T i)) (r : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c, ∀ᶠ i in M.mix.support, (x i).Pays .full (r i) ε c

lemma Weaves.cheap (h : w.Good) (g : Weaves w e x y)
    (hr : M.mix.has (fun i => r i * M.lens.b) r')
    (hK : ∀ᶠ i in M.mix.support, r i ∈ Set.Icc 0 K) (hb : Budgeted M x r) :
    y.Cheap .full r' := by
  intro ε hε
  obtain ⟨c,hc⟩ := hb ε hε
  exact ⟨c, g.pays h hr hK hc⟩

lemma Budgeted.tight (hK : ∀ᶠ i in M.mix.support, r i ∈ Set.Icc 0 K)
    (hb : Budgeted M x r) (B : t.Frame L) (hB : B.val.band.len = t.L)
    (s : ℝ) (hs : s = 0) :
    M.Tight (A := fun i => (T i).S B s) (fun i => x i B s) := by
  intro ε hε
  have hp : 0 < max K 1 * B.val.age := mul_pos (lt_max_of_lt_right one_pos) B.val.pos
  obtain ⟨c,hc⟩ := hb _ (div_pos hε hp)
  obtain ⟨a,d,ha⟩ := approx hK hc B hB s hs
  refine ⟨d,?_⟩
  filter_upwards [hK,ha] with i hk hi
  refine ⟨a i, hi.1.trans ?_, hi.2.2⟩
  rw [mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hk.2.trans (le_max_left K 1)) B.val.pos.le)
    (div_pos hε hp).le) (div_mul_cancel₀ _ hp.ne').le

/-- Purity plus its consequences used here. -/
structure Glyph.Refined {V : ETape Q L} (y : Glyph t V) : Prop extends y.Pure .full where
  back (q) (B : t.Frame L) {u s} : u ≤ s → (V.radSG q B u s).pull (y B u) = y B s
  join {B C D} (hg : SplitFrame B C D) (s) :
    (V.resG B C s).push (y C s) ⊔ (V.resG B D s).push (y D s) = y B s

lemma Budgeted.weave (hL : t.L ≤ L) (h : w.Good) (e : M.Route T V)
    (hK : ∀ᶠ i in M.mix.support, r i ∈ Set.Icc 0 K)
    (hx : ∀ᶠ i in M.mix.support, (x i).Refined)
    (hb : Budgeted M x r) : ∃ y, Weaves w e x y := by
  let U (B : t.Frame L) (s : ℝ) :=
    ∃ b, w.cut (e.slot B s) (fun i => x i (M.lens.frame B) (M.lens.width s)) b
  have uz : ∀ B, U B 0 := by
    refine all_frames hL ?_ ?_ ?_
    · intro B hB
      exact h.tight _ (hb.tight hK (M.lens.frame B) ((M.lens.len _).trans hB) _ M.lens.width_zero)
    · rintro B C hc ⟨b,g⟩
      refine ⟨_, h.congr (h.pull (e.slot C 0) (fun i => (T i).res ..) g) ?_⟩
      exact hx.mono fun i hi => hi.restrict (B := M.lens.frame B) (C := M.lens.frame C)
        trivial trivial (M.lens.box_mono hc)
    · rintro B C D hg ⟨c,g⟩ ⟨d,k⟩
      refine ⟨_, h.congr (h.sup (h.push (e.slot B 0) (fun i => (T i).res ..) g)
        (h.push _ (fun i => (T i).res ..) k)) ?_⟩
      exact hx.mono fun i hi => hi.join (hg.lens M.lens) _
  let q : Nat.Primes := ⟨2,Nat.prime_two⟩
  have ua (B s) : U B s := by
    obtain ⟨b,g⟩ := uz B
    rcases le_total 0 s with hp | hp
    · refine ⟨_, h.congr (h.pull (e.slot B s) (fun i => (T i).radS q ..) g) ?_⟩
      exact hx.mono fun i hi => hi.back q (M.lens.frame B) (M.lens.width_mono hp)
    · refine ⟨_, h.congr (h.push (e.slot B s) (fun i => (T i).radS q ..) g) ?_⟩
      exact hx.mono fun i hi => hi.stable (B := M.lens.frame B) q trivial trivial (M.lens.width_mono hp)
  exact ⟨fun B s => (ua B s).choose, fun B s => (ua B s).choose_spec⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
