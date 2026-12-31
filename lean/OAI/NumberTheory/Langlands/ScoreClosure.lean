module

public import OAI.NumberTheory.Langlands.Price.ScoreAPI
import OAI.NumberTheory.Langlands.Probe.AscentBuild
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# The single-score cut via extraction and attainment

For X having positive piece, extract a high positive piece:
descend to a minimal piece of sufficiently high (positive) score;
it is high by a quotient criterion using admissibility of the score.
Conversely, once we have a high piece, ascend among high pieces with
at least that score until maximal; by extraction the remainder is low.
Thus the cuts. Also this guarantees that a high nonzero X in the band
has positive score: start the ascent with a high positive piece, and
it must end with all of X.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory Limits TriCat

lemma reach_peak {α : Type*} [Preorder α] {R : α → Prop} {v : α → ℝ}
    (mono : ∀ ⦃x y⦄, R x → R y → x ≤ y → v x ≤ v y)
    (close : ∀ s : ℕ → α, (∀ n, R (s n)) → (∀ n, s n ≤ s (n+1)) →
      ∃ x, R x ∧ ∀ n, s n ≤ x)
    (init : ∃ x, R x) : ∃ x, R x ∧ ∀ y, R y → x ≤ y → v y ≤ v x := by
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  let β := {x // R x}
  have step (n : ℕ) (x : β) :
      ∃ z : β, x.1 ≤ z.1 ∧ ∀ y, R y → x.1 ≤ y → q n < v y → q n < v z.1 := by
    by_cases h : ∃ y, R y ∧ x.1 ≤ y ∧ q n < v y
    · obtain ⟨y, hy, le, gt⟩ := h
      exact ⟨⟨y, hy⟩, le, fun _ _ _ _ => gt⟩
    · exact ⟨x, le_rfl, fun y hy le gt => (h ⟨y, hy, le, gt⟩).elim⟩
  choose f le good using step
  obtain ⟨x, hx⟩ := init
  let s : ℕ → β := Nat.rec ⟨x, hx⟩ f
  obtain ⟨z, hz, ub⟩ := close (fun n => (s n).1) (fun n => (s n).2) (fun n => le n _)
  refine ⟨z, hz, fun y hy ly => ?_⟩
  by_contra! lt
  obtain ⟨r, lo, hi⟩ := exists_rat_btwn lt
  obtain ⟨n, rfl⟩ := hq r
  exact lo.not_ge ((good n (s n) y hy ((ub n).trans ly) hi).le.trans
    (mono (s (n+1)).2 hz (ub (n+1))))

/-- A window and admissible score. -/
structure ScoreWindow (C : TriCat.{0}) where
  P : Price C
  S : C → ℝ
  a : ℝ
  b : ℝ
  charge : IsCharge S
  bound : ∃ K : ℝ, ∀ X, |S X| ≤ K * P.mass X
  ab : a ≤ b
  width : b < a+1
  sign (X : C) : P.Ioc b (a+1) X → 0 ≤ S X
  comp : P.Complete

namespace ScoreWindow

variable {C : TriCat.{0}} (W : ScoreWindow C) {X : C}

abbrev Band (s : Splinter X) : Prop := s.Band W.P W.a W.b

abbrev deg (s : Splinter X) : ℝ := s.deg W.P W.a

/-- The proposed nonpositive and positive parts. -/
def Low (X : C) : Prop :=
  W.P.Low W.b X ∧ ∀ s : Splinter X, W.Band s → W.S s.A ≤ 0

def High (X : C) : Prop :=
  W.P.High W.a X ∧ ∀ Y : C, W.Low Y → ∀ f : X ⟶ Y, f = 0

/-- The attainment statements used. -/
def Asc : Prop :=
  ∀ {X : C} {r : ℝ},
    (∃ s : Splinter X, W.Band s ∧ r ≤ W.S s.A ∧ W.High s.A) →
    ∃ s, W.Band s ∧ r ≤ W.S s.A ∧ W.High s.A ∧
      ∀ t : Splinter X, W.Band t → r ≤ W.S t.A → W.High t.A → s ≤ t → W.deg t ≤ W.deg s

def Desc : Prop :=
  ∀ {X : C} {r : ℝ},
    (∃ s : Splinter X, W.Band s ∧ r ≤ W.S s.A) →
    ∃ s, W.Band s ∧ r ≤ W.S s.A ∧
      ∀ t : Splinter X, W.Band t → r ≤ W.S t.A → t ≤ s → W.deg s ≤ W.deg t

lemma low_in (x : W.P.Low W.a X) : W.Low X := by
  refine ⟨W.P.low_mono x W.ab, fun s h => ?_⟩
  have z := W.P.isZero h.1 (W.P.low_left s.tri.ext x h.2 W.width.le)
  exact (W.charge.isZero z).le

lemma high_of_orth (h : ∀ Y, W.Low Y → ∀ f : X ⟶ Y, f = 0) : W.High X :=
  ⟨W.P.high_of_orth (fun _ l => h _ (W.low_in l)), h⟩

lemma high_in (x : W.P.High W.b X) : W.High X :=
  W.high_of_orth (fun _ l => W.P.orth x l.1)

lemma high_ext {A B : C} (t : C.ext A X B) (a : W.High A) (b : W.High B) : W.High X :=
  W.high_of_orth (fun _ l => t.left (a.2 _ l) (b.2 _ l))

lemma high_right {A B : C} (t : C.ext A X B) (a : W.P.High W.a A)
    (x : W.High X) : W.High B := by
  obtain ⟨_, s⟩ := C.exists_susp A
  exact W.high_ext (t.rot s) x (W.high_in (W.P.high_shift s a W.width.le))

lemma zero (h : W.High X) (l : W.Low X) : IsZero X :=
  (IsZero.iff_id_eq_zero X).2 (h.2 _ l _)

end ScoreWindow
end OAI.NumberTheory.Langlands.Probe

namespace OAI.NumberTheory.Langlands.Probe.ScoreWindow

open CategoryTheory Limits TriCat

variable {C : TriCat.{0}} (W : ScoreWindow C) {X : C}

/-- Quotient criterion. -/
lemma high (x : W.P.High W.a X)
    (h : ∀ s : Splinter X, W.Band s → W.S s.B ≤ 0 → IsZero s.B) :
    W.High X := by
  refine ⟨x, fun Y y f => ?_⟩
  obtain ⟨F, g, tr⟩ := C.fiber f
  obtain ⟨t, ht⟩ := Splinter.has_cut W.P F W.a
  obtain ⟨K, q, tq⟩ := C.cone (t.i ≫ g)
  obtain ⟨_, k, tk, _, eq⟩ := t.tri.oct tr tq
  have lo := W.P.low_ext tk.ext (W.P.low_mono ht.2 W.ab) y.1
  have hi := W.P.high_right tq.ext x ht.1 (by linarith)
  have enough : W.S K ≤ 0 → IsZero K := h ⟨_, _, _, _, tq⟩ ⟨ht.1, lo⟩
  -- K embeds into the low object Y modulo a positive piece.
  obtain ⟨Z, z, tz⟩ := C.cone k
  have zl := (W.P.low_susp (tk.susp tz)).mpr ht.2
  obtain ⟨v, hv⟩ := Splinter.has_cut W.P Z W.b
  obtain ⟨A, _, ta⟩ := C.fiber (z ≫ v.q)
  have e := tz.coct_ext v.tri ta
  have ah := W.P.high_ext e hi (W.P.high_mono hv.1 W.ab)
  have nonpos : W.S A ≤ 0 := y.2 ⟨_, _, _, _, ta⟩ ⟨ah, hv.2⟩
  rw [W.charge e] at nonpos
  have pos := W.sign v.A ⟨hv.1, W.P.low_left v.tri.ext zl hv.2 (by linarith [W.width])⟩
  have zero := enough (by linarith)
  rw [← eq, zero.eq_of_src k 0, comp_zero]

lemma extract (desc : W.Desc) (x : W.P.Low W.b X) (nl : ¬ W.Low X) :
    ∃ s : Splinter X, W.Band s ∧ 0 < W.S s.A ∧ W.High s.A := by
  simp only [Low, x, true_and, not_forall, not_le, exists_prop] at nl
  obtain ⟨p, hp, pos⟩ := nl
  obtain ⟨s, hs, ge, bot⟩ := desc ⟨p, hp, le_rfl⟩
  refine ⟨s, hs, pos.trans_le ge, W.high hs.1 ?_⟩
  intro t ht nonpos
  obtain ⟨_, _, tr⟩ := C.cone (t.i ≫ s.i)
  let v : Splinter X := ⟨_, _, _, _, tr⟩
  have hv : W.Band v := ⟨ht.1, W.P.low_ext (t.tri.oct_ext s.tri tr) ht.2 hs.2⟩
  rw [W.charge t.tri.ext] at ge
  have deg := bot v hv (ge.trans (add_le_of_nonpos_right nonpos)) ⟨t.i, rfl⟩
  exact t.tri.iso₁_iff.mp (hv.iso hs W.width deg rfl)

lemma ascend (asc : W.Asc) (desc : W.Desc) {r : ℝ}
    (init : ∃ s : Splinter X, W.Band s ∧ r ≤ W.S s.A ∧ W.High s.A) :
    ∃ s : Splinter X, W.High s.A ∧ W.Low s.B ∧ r ≤ W.S s.A := by
  obtain ⟨s, hs, le, sh, top⟩ := asc init
  refine ⟨s, sh, ?_, le⟩
  by_contra nl
  obtain ⟨t, ht, pos, th⟩ := W.extract desc hs.2 nl
  obtain ⟨A, _, tr⟩ := C.fiber (s.q ≫ t.q)
  let v : Splinter X := ⟨_, _, _, _, tr⟩
  obtain ⟨f, _, tf, eq, _⟩ := s.tri.coct t.tri tr
  have vh := W.high_ext tf.ext sh th
  have hv : W.Band v := ⟨vh.1, ht.2⟩
  have vscore : r ≤ W.S A := by rw [W.charge tf.ext]; linarith
  have deg := top v hv vscore vh ⟨f, eq⟩
  have zero := tf.iso₁_iff.mp (hs.iso hv W.width deg eq)
  exact pos.not_ge (W.charge.isZero zero).le

theorem exists_cut (asc : W.Asc) (desc : W.Desc) :
    Nonempty (Price.ScoreCut W.P W.S W.a W.b) := by
  refine ⟨W.High, W.Low, W.high_in, fun h => h.1, W.low_in, fun h => h.1,
    fun h => h.2 _, ?_, ?_, ?_⟩
  · intro X
    obtain ⟨p, hp⟩ := Splinter.has_cut W.P X W.b
    obtain ⟨s, h, l, _⟩ := W.ascend asc desc
      ⟨p, hp.mono W.ab le_rfl, le_rfl, W.high_in hp.1⟩
    exact ⟨_, _, h, l, s.tri.ext⟩
  · intro X h b nz
    obtain ⟨p, hp, pos, ph⟩ := W.extract desc b (fun l => nz (W.zero h l))
    obtain ⟨s, a, l, ge⟩ := W.ascend asc desc ⟨p, hp, le_rfl, ph⟩
    have z := W.zero (W.high_right s.tri.ext a.1 h) l
    rw [W.charge s.tri.ext, W.charge.isZero z, add_zero]
    exact pos.trans_le ge
  · intro X l a
    exact l.2 ⟨_, _, _, _, C.id₁ X⟩ ⟨a, W.P.low_zero _ (isZero_zero _)⟩

end OAI.NumberTheory.Langlands.Probe.ScoreWindow

namespace OAI.NumberTheory.Langlands.Probe.ScoreWindow

open CategoryTheory Limits TriCat

variable {C : TriCat.{0}} (W : ScoreWindow C) {X : C}

lemma hasAsc : W.Asc := by
  intro X r init
  let R (s : Splinter X) := W.Band s ∧ r ≤ W.S s.A ∧ W.High s.A
  suffices ∃ s, R s ∧ ∀ t, R t → s ≤ t → W.deg t ≤ W.deg s by
    obtain ⟨s, ⟨hs, le, sh⟩, top⟩ := this
    exact ⟨s, hs, le, sh, fun t a b c => top t ⟨a,b,c⟩⟩
  refine reach_peak (fun _ _ s t => s.1.deg_le t.1 W.width.le) ?_ init
  intro s hs le
  obtain ⟨t, asc, ap⟩ := Splinter.build W.comp W.ab W.width (fun n => (hs n).1) le
  refine ⟨t, ⟨asc.band, ?_, W.high_of_orth ?_⟩, asc.le⟩
  · exact ge_of_tendsto' (ap.charge W.charge W.bound) (fun n => (hs n).2.1)
  · intro Y y f
    refine asc.vanish W.ab W.width f y.1 (fun n => ?_)
    obtain ⟨g, hg⟩ := asc.le n
    exact ⟨g, hg, (hs n).2.2.2 _ y _⟩

private lemma recut {t : Splinter X} (a : W.P.Ge W.a t.A) (b : W.P.Low W.b t.B) :
    ∃ s, W.Band s ∧ W.S t.A ≤ W.S s.A ∧ s ≤ t := by
  obtain ⟨A, B, ah, bl, i, _, tr⟩ := W.P.exists_cut W.a t.A
  obtain ⟨_, _, ts⟩ := C.cone (i ≫ t.i)
  refine ⟨⟨_, _, _, _, ts⟩, ⟨ah, W.P.low_ext (tr.oct_ext t.tri ts) (W.P.low_mono bl W.ab) b⟩,
    ?_, i, rfl⟩
  rw [W.charge tr.ext]
  suffices W.S B ≤ 0 from add_le_of_nonpos_right this
  have ba : W.b - 1 < W.a := by linarith [W.width]
  have bh := W.P.high_right tr.ext (a ba) ah (by linarith)
  obtain ⟨Z, shift⟩ := C.exists_susp B
  have pos := W.sign Z ⟨W.P.high_shift shift bh (by linarith), (W.P.low_susp shift).mpr bl⟩
  rwa [W.charge.susp shift, neg_nonneg] at pos

lemma hasDesc : W.Desc := by
  intro X r init
  let R (s : Splinter X) := W.Band s ∧ r ≤ W.S s.A
  suffices ∃ s, R s ∧ ∀ t, R t → t ≤ s → -W.deg t ≤ -W.deg s by
    obtain ⟨s, ⟨hs, le⟩, bot⟩ := this
    exact ⟨s, hs, le, fun t a b c => neg_le_neg_iff.mp (bot t ⟨a,b⟩ c)⟩
  refine reach_peak (α := OrderDual (Splinter X)) (R := R) (v := fun x => -W.deg x)
    (fun _ _ s t l => neg_le_neg (t.1.deg_le s.1 W.width.le l)) ?_ init
  intro s hs le
  obtain ⟨t, lb, ap, bp⟩ := Splinter.descend W.comp W.ab W.width (fun n => (hs n).1) le
  have ge := ge_of_tendsto' (ap.charge W.charge W.bound) (fun n => (hs n).2)
  obtain ⟨u, hu, ge', ut⟩ := W.recut (t := t)
    (ap.ge (fun n => (hs n).1.1)) (bp.low (fun n => (hs n).1.2))
  exact ⟨u, ⟨hu, ge.trans ge'⟩, fun n => ut.trans (lb n)⟩

end OAI.NumberTheory.Langlands.Probe.ScoreWindow

namespace OAI.NumberTheory.Langlands.Price

public theorem scoreAPI : ScoreAPI where
  exists_cut {C P S a b} comp charge bound ab width sign := by
    let W : Probe.ScoreWindow C := ⟨P,S,a,b,charge,bound,ab,width,sign,comp⟩
    exact W.exists_cut W.hasAsc W.hasDesc

end OAI.NumberTheory.Langlands.Price
