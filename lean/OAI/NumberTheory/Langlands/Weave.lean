module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Glyph
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.WarpBasic

/-!
# Glyph blends

How full-width glyphs pass through a loom.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Blend Filter

variable {ι : Type} {R : ι → Arith} {S : Arith} {P : ∀ i, PrimePlaces (R i)} {Q : PrimePlaces S}
  {M : Loom P Q} {w : Warp M} {L : ℝ} {t : Terrain}
  {T : ∀ i, ETape (P i) L} {V : ETape Q L} {p : t.good}

@[instance_reducible]
def _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Lens.frame (z : Lens) (B : t.Frame L) : t.Frame L :=
  ⟨z.box B, by simpa using B.property⟩

lemma SplitFrame.lens {B C D : t.Frame L} (h : SplitFrame B C D) (z : Lens) :
    SplitFrame (z.frame B) (z.frame C) (z.frame D) where
  cle := z.box_mono h.cle
  dle := z.box_mono h.dle
  cage := congrArg z.width h.cage
  dage := congrArg z.width h.dage
  lo := by simp [Lens.frame, z.band_eq, h.lo]
  mid := by simp [Lens.frame, z.band_eq, h.mid]
  hi := by simp [Lens.frame, z.band_eq, h.hi]

/-- The new glyph is the transport of old ones. -/
def Weaves (w : Warp M) (e : M.Route T V) (x : ∀ i, Glyph t (T i)) (y : Glyph t V) : Prop :=
  ∀ (B : t.Frame L) s, w.cut (e.slot B.val s) (fun i => x i (M.lens.frame B) (M.lens.width s)) (y B s)

/-- Transported Ink. -/
def dye (w : Warp M) (e : M.Route T V) (k : ∀ i, Ink t (T i) p) : Ink t V p :=
  fun j B s a b => w.win p a b (e.slot B s) fun i =>
    k i j (M.lens.frame B) (M.lens.width s) (M.lens.time a) (M.lens.time b)

lemma dye_pure (h : w.Good) (e : M.Route T V) {k : ∀ i, Ink t (T i) p}
    (hk : ∀ᶠ i in M.mix.support, (k i).Pure .full) :
    (dye w e k).Pure .full where
  away j {q B u s a b} hn _ _ hu hab := by
    rw [e.radS, h.reduce p _ _ _ hab, dye, dye, ← h.win_push p hab]
    exact h.win_congr p hab _ (hk.mono fun i hi =>
      hi.away (B := M.lens.frame B) j hn trivial trivial
        (M.lens.width_mono hu) (M.lens.time_mono hab))
  restrict j {B C s a b} _ _ hc hab := by
    rw [e.res, h.reduce p _ _ _ hab, dye, dye, ← h.win_pull p hab]
    exact h.win_congr p hab _ (hk.mono fun i hi =>
      hi.restrict (B := M.lens.frame B) (C := M.lens.frame C) j trivial trivial
        (M.lens.box_mono hc) (M.lens.time_mono hab))
  cross j {B C s a b l} _ _ hc := by
    rw [e.cross p _ _ _ hc.le, dye, dye, ← h.win_pull p hc.le]
    exact h.win_congr p hc.le _ (hk.mono fun i hi =>
      hi.cross (B := M.lens.frame B) (C := M.lens.frame C) j trivial trivial (M.lens.cross hc))
  pre j {B s a b c} _ hab hbc := by
    unfold dye
    rw [← h.win_pre p _ _ hab hbc]
    exact h.win_congr p hab _ (hk.mono fun i hi =>
      hi.pre (B := M.lens.frame B) j trivial
        (M.lens.time_mono hab) (M.lens.time_mono hbc))
  suf j {B s a b c} _ hab hbc := by
    unfold dye
    rw [← h.win_suf p _ _ hab hbc]
    exact h.win_congr p hbc _ (hk.mono fun i hi =>
      hi.suf (B := M.lens.frame B) j trivial
        (M.lens.time_mono hab) (M.lens.time_mono hbc))

lemma dye_flat (h : w.Exact) (e : M.Route T V) {k : ∀ i, Ink t (T i) p}
    (hk : ∀ᶠ i in M.mix.support, (k i).Flat .full) :
    Ink.Flat (dye w e k) .full := by
  intro j B s a b _ hab
  unfold dye
  exact h.win_congr p hab _ (hk.mono fun i hi => hi j trivial (M.lens.time_mono hab))

namespace Weaves

variable {e : M.Route T V} {x : ∀ i, Glyph t (T i)} {y : Glyph t V} (g : Weaves w e x y)
include g

lemma pure (h : w.Exact) (hx : ∀ᶠ i in M.mix.support, (x i).Pure .full) :
    y.Pure .full where
  stable := by
    intro q B u s _ _ hu
    rw [ETape.radSG, e.radS]
    exact h.eq (h.push _ _ (g B s)) (g B u)
      (hx.mono fun i hi =>
        hi.stable (B := M.lens.frame B) q trivial trivial (M.lens.width_mono hu))
  restrict {B C s} _ _ hc := by
    rw [ETape.resG, e.res]
    exact h.eq (h.pull _ _ (g B s)) (g C s)
      (hx.mono fun i hi =>
        hi.restrict (B := M.lens.frame B) (C := M.lens.frame C) trivial trivial
          (M.lens.box_mono hc))
  split {B C D s} hs _ :=
    (h.rank (g B s)).eq ((h.rank (g C s)).add (h.rank (g D s)))
      (hx.mono fun i hi => hi.split (hs.lens M.lens) trivial)

lemma ink (h : w.Good) {k : ∀ i, Ink t (T i) p}
    (hk : ∀ᶠ i in M.mix.support, (k i).For .full (x i)) :
    (dye w e k).For .full y where
  toPure := dye_pure h e (hk.mono fun i hi => hi.toPure)
  zero {B s a b} _ hab := by
    rw [dye, ← h.sp p hab (g B s)]
    exact h.win_congr p hab _ (hk.mono fun i hi => hi.zero trivial (M.lens.time_mono hab))
  periodic j {B s a b} _ hab := by
    unfold dye
    exact h.win_congr p hab _ (hk.mono fun i hi => hi.periodic j trivial (M.lens.time_mono hab))

lemma splits (h : w.Good) {u v : ∀ i, Ink t (T i) p} {j}
    (hs : ∀ᶠ i in M.mix.support, Ink.Splits (u i) (v i) .full j (x i)) :
    Ink.Splits (dye w e u) (dye w e v) .full j y := by
  intro B s a b _ hab
  dsimp only [dye]
  rw [← h.sp p hab (g B s), ← h.win_inf p hab, ← h.win_inf p hab, ← h.win_sup p hab]
  exact h.win_congr p hab _ (hs.mono fun i hi =>
    hi (B := M.lens.frame B) trivial (M.lens.time_mono hab))

lemma backed (h : w.Good) (hn : ∀ s, 0 ≤ s → (V.T s).Neutral)
    (hb : ∀ᶠ i in M.mix.support, (x i).Backed .full) : y.Backed .full := by
  have hex (i) : ∃ r k, (x i).Backed .full → (x i).Backing .full r k := by
    by_cases h : (x i).Backed .full
    · obtain ⟨r, k, he⟩ := h
      exact ⟨r, k, fun _ => he⟩
    · exact ⟨0, fun _ => ⊥, fun h' => (h h').elim⟩
  choose r k he using hex
  have hh : ∀ᶠ i in M.mix.support, (x i).Backing .full (r i) (k i) := hb.mono he
  have ht (s) : ∃ z, ∀ hs : 0 ≤ s,
      w.cut (e.tape hs) (fun i => k i (M.lens.width s)) z ∧ (V.T s).Clear z := by
    by_cases hs : 0 ≤ s
    · obtain ⟨z, hz⟩ := h.clear (e.tape hs) (fun i => k i (M.lens.width s)) (hn s hs)
        (hh.mono fun i hi => hi.clear (M.lens.width_nonneg hs))
      exact ⟨z, fun _ => hz⟩
    · exact ⟨⊥, fun h => (hs h).elim⟩
  choose z hz using ht
  have hr : M.mix.has (fun i => r i * M.lens.b) (rk (z 1)) := by
    refine (h.rank (hz 1 zero_le_one).1).congr ?_
    filter_upwards [hh] with i hi
    rw [hi.length (M.lens.width_nonneg zero_le_one), M.lens.width_eq, mul_one]
  refine ⟨rk (z 1), z, fun hs => (hz _ hs).2, ?_, ?_, ?_, ?_⟩
  · intro s hs
    refine (h.rank (hz s hs).1).eq (hr.mul s) ?_
    filter_upwards [hh] with i hi
    rw [hi.length (M.lens.width_nonneg hs), M.lens.width_eq, mul_assoc]
  · intro B s _
    refine (h.rank (g B s)).eq (hr.mul _) ?_
    filter_upwards [hh] with i hi
    rw [hi.slot trivial]
    rw [show (M.lens.frame B).val = M.lens.box B from rfl,
      M.lens.mass, M.lens.width_eq, mul_assoc]
  · intro q u s hu hus
    rw [ETape.radTG, e.radT q hu (hu.trans hus)]
    exact h.le (h.push _ _ (hz s (hu.trans hus)).1) (hz u hu).1 (hh.mono fun i hi =>
      hi.rad q (M.lens.width_nonneg hu) (M.lens.width_mono hus))
  · intro B s _ hs
    rw [ETape.evG, e.ev B hs]
    exact h.le (h.push _ _ (g B s)) (hz s hs).1
      (hh.mono fun i hi =>
        hi.ev (B := M.lens.frame B) trivial (M.lens.width_nonneg hs))

end Weaves

end OAI.NumberTheory.Langlands.GaloisReciprocity
