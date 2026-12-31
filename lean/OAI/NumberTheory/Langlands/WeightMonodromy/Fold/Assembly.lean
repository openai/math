module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Ink
public import OAI.NumberTheory.Langlands.Track
import OAI.NumberTheory.Langlands.Enlarge
import OAI.NumberTheory.Langlands.BandMeasure

/-!
# Assembling qualitative interpolation

It suffices to place single-label short strips simultaneously at an anchor and one
other place, on arbitrarily wide tiles. We only ask for asymptotic specialization.
Uniqueness gives simultaneous placement at all places. Projection gives all widths
and compatibility with digits. On widths passing a local fit test, asymptotic
specialization automatically means exact specialization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Fold

open Thick

variable {V : Type} {n : V → ℝ} {R : AR n} {s : R.Stationary}
  {d : Desk R} {K : GField} {p : Nat.Primes} {v : V} {C : Canvas d K p v}
  {D D' : ℝ} {x y : StepProfile K.G} {δ ε : Digits}

lemma Desk.deg_digits (d : Desk R) (hf : R.Flat) (K p D δ) :
    R.d _ (d.digits K p D δ) = 0 := by
  refine Finset.sup_induction (p := fun U => R.d _ U = 0)
    (R.d_bot _) (fun _ h _ => hf.d_sup_zero h) (fun _ _ => ?_)
  rw [digit, Mor.push_top]
  exact hf.d_range _

private lemma track_unique (hd : d.Law) (h : D ≤ 0)
    (z z' : Win.Track (R.win v (d.tile K p D))) : z = z' := by
  funext a b
  have e (U : Sb (R.win v (d.tile K p D) a b)) : U = ⊤ := by
    apply eq_of_le_of_rk_ge le_top
    rw [Sb.rk_top, R.len_win, (hd.digits K p).len_tile, max_eq_right h, mul_zero, mul_zero]
    exact rk_nonneg _
  rw [e (z a b), e (z' a b)]

private lemma thin (h : 0 ≤ D') (h' : D' ≤ D) : Desk.Cut D D' 0 :=
  ⟨h, le_rfl, by simpa [Digits.total] using h'⟩


namespace Canvas.Law

variable (hc : C.Law s)
include hc

lemma ticking_plus (hδ : 0 ≤ δ) (h : C.phase.cost x + δ.total ≤ D) :
    Win.Ticking (s.clock v _) (C.plus D x δ) (x.mass + K.d * δ.total) where
  toStrict := hc.fit hδ h
  exact := (R.win_law v _).toExact
  move := hc.clock _ _ hδ

lemma ticking_rect (h : C.phase.cost x ≤ D) :
    Win.Ticking (s.clock v _) (C.rect D x) x.mass := by
  have h' : C.phase.cost x + (0 : Digits).total ≤ D := by simpa [Digits.total] using h
  simpa [Canvas.rect, Digits.total] using hc.ticking_plus le_rfl h'

/-- Asymptotic join identity, unconditionally on widths, by restriction. -/
lemma close_join (hd : d.Law) (D x y) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    Win.Close (C.plus D (x ⊔ y) (δ ⊔ ε)) (C.plus D x δ ⊔ C.plus D y ε) := by
  rcases le_total D 0 with h | h
  · rw [track_unique hd h (C.plus _ _ _) (C.plus D x δ ⊔ C.plus D y ε)]
    exact .refl _
  obtain ⟨W, hW, hW'⟩ := exists_ge_ge D (C.phase.cost (x ⊔ y) + (δ ⊔ ε).total)
  have hh := (hc.join hδ hε hW').push ((R.win v).map (d.proj K p W D 0))
  have he (x δ) (hδ : 0 ≤ δ) (a b) := hc.project_plus (thin h hW) x hδ a b
  simp only [add_zero] at he
  simp only [Pi.sup_apply, Mor.push_sup, he _ (δ ⊔ ε) (hδ.trans le_sup_left),
    he _ δ hδ, he _ ε hε] at hh
  exact hh

variable (hf : R.Flat) (hd : d.Law)
  {U : Sb (R.gen (d.tile K p D))}

include hf

lemma approach_digit (D) (hδ : 0 ≤ δ) :
    R.Approaches v (d.digits K p D δ) (C.plus D 0 δ) := by
  rw [hc.zero D hδ]
  exact (AR.approximable_of_ne_bot (by simp [d.deg_digits hf])).approaches v

lemma approach_push (h : Desk.Cut D D' δ) (hε : 0 ≤ ε)
    (hu : R.Approaches v U (C.plus D x (ε + δ))) :
    R.Approaches v ((R.gen.map (d.proj K p D D' δ)).push U) (C.plus D' x ε) := by
  have hh := hu.push hf (d.proj K p D D' δ)
  simp only [hc.project_plus h x hε] at hh
  exact hh

include hd

lemma approach_plus (hu : R.Approaches v U (C.rect D x)) (hδ : 0 ≤ δ) :
    R.Approaches v (U ⊔ d.digits K p D δ) (C.plus D x δ) := by
  have h := hc.close_join hd D x 0 le_rfl hδ
  rw [sup_eq_right.mpr hδ, sup_eq_left.mpr (show 0 ≤ x from bot_le)] at h
  exact (hu.sup (hc.approach_digit hf D hδ)).trans h.symm


omit hd in
lemma approach_zero (D) : R.Approaches v ⊥ (C.rect D 0) := by
  simpa [Desk.digits] using! hc.approach_digit hf D le_rfl

omit hf in
lemma approach_sup {T} (hu : R.Approaches v U (C.rect D x))
    (ht : R.Approaches v T (C.rect D y)) :
    R.Approaches v (U ⊔ T) (C.rect D (x ⊔ y)) := by
  have h := hc.close_join hd D x y le_rfl le_rfl
  rw [sup_idem] at h
  exact (hu.sup ht).trans h.symm

lemma approach_project (hu : R.Approaches v U (C.rect D x)) (h : Desk.Cut D D' δ) :
    R.Approaches v ((R.gen.map (d.proj K p D D' δ)).push U) (C.rect D' x) := by
  have e : (R.gen.map (d.proj K p D D' δ)).push (d.digits K p D δ) = ⊥ := by
    refine AR.Approaches.unique ?_ (hc.approach_zero hf D')
    apply hc.approach_push hf h le_rfl
    rw [zero_add]
    exact hc.approach_digit hf D h.widths
  rw [← sup_bot_eq ((R.gen.map _).push U), ← e, ← Mor.push_sup]
  apply hc.approach_push hf h le_rfl
  rw [zero_add]
  exact hc.approach_plus hf hd hu h.widths


lemma paints (i : Ink d K p)
    (hi : ∀ D x, R.Approaches v (i.mark D x) (C.rect D x)) :
    i.Paints C where
  plus_approaches D x _ := hc.approach_plus hf hd (hi D x)
  plus_sp hδ h := (hc.approach_plus hf hd (hi _ _) hδ).sp_eq (hc.ticking_plus hδ h)
  plus_len hδ h := (hc.approach_plus hf hd (hi _ _) hδ).rk_eq (hc.fit hδ h)

lemma ink_law (i : Ink d K p) (hi : i.Paints C) : i.Law where
  approx D x := (hi.approaches D x).approximable
  zero D := (hi.approaches D 0).unique (hc.approach_zero hf D)
  join D x y := (hi.approaches D _).unique
    (hc.approach_sup hd (hi.approaches D x) (hi.approaches D y))
  project h x := (hc.approach_project hf hd (hi.approaches _ x) h).unique (hi.approaches _ x)
  len_le D x := by
    rcases le_total D 0 with h | h
    · refine (rk_mono (show i.mark D x ≤ ⊤ from le_top)).trans ?_
      rw [Sb.rk_top, (hd.digits K p).len_tile, max_eq_right h, mul_zero]
      exact x.mass_nonneg
    obtain ⟨W, hW, hW'⟩ := exists_ge_ge D (C.phase.cost x)
    rw [(hi.approaches D x).unique
      (hc.approach_project hf hd (hi.approaches W x) (thin h hW)), ← hi.len hW']
    exact Length.sb_push_le ..

end Canvas.Law


/-- Simultaneous placements of strips, cofinally in width. -/
def StripPlacements (Cs : (v : V) → Canvas d K p v) (anchor : V) : Prop :=
  ∀ (v : V) (g : K.G) (a b w : ℝ), a < b → b - a ≤ 1 / 8 → 0 < w →
    let x := (Band.one g a b).profile w
    ∀ D, ∃ D' ≥ D, ∃ U,
      R.Approaches anchor U ((Cs anchor).rect D' x) ∧ R.Approaches v U ((Cs v).rect D' x)

/-- Qualitative interpolation from simultaneous strips. -/
theorem assemble_ink {Cs : (v : V) → Canvas d K p v} {anchor : V}
    (hf : R.Flat) (hd : d.Law) (hc : ∀ v, (Cs v).Law s)
    (h : StripPlacements Cs anchor) :
    ∃ i : Ink d K p, i.Good Cs := by
  have pair (D x) (v : V) :
      ∃ U, R.Approaches anchor U ((Cs anchor).rect D x) ∧
        R.Approaches v U ((Cs v).rect D x) := by
    rcases le_total D 0 with hD | hD
    · have aux (u : V) : R.Approaches u ⊥ ((Cs u).rect D x) := by
        rw [track_unique hd hD ((Cs u).rect D x) ((Cs u).rect D 0)]
        exact (hc u).approach_zero hf D
      exact ⟨_, aux anchor, aux v⟩
    let P (x) := ∃ U, R.Approaches anchor U ((Cs anchor).rect D x) ∧
      R.Approaches v U ((Cs v).rect D x)
    refine StepProfile.short_induction x (P := P) (ε := 1 / 8) (by norm_num)
      ⟨_, (hc _).approach_zero hf D, (hc _).approach_zero hf D⟩ ?_ ?_
    · intro x y _ ihx ihy
      obtain ⟨_, hx, hx'⟩ := ihx
      obtain ⟨_, hy, hy'⟩ := ihy
      exact ⟨_, (hc _).approach_sup hd hx hy, (hc _).approach_sup hd hx' hy'⟩
    · intro g a b w ha hb hw
      obtain ⟨W, hW, _, hx, hx'⟩ := h v g a b w ha hb hw D
      exact ⟨_, (hc _).approach_project hf hd hx (thin hD hW),
        (hc _).approach_project hf hd hx' (thin hD hW)⟩
  let i : Ink d K p := ⟨fun D x => (pair D x anchor).choose⟩
  have hi (v : V) : i.Paints (Cs v) := by
    refine (hc v).paints hf hd i fun D x => ?_
    obtain ⟨U, hu, hu'⟩ := pair D x v
    have e : i.mark D x = U := (pair D x anchor).choose_spec.1.unique hu
    rw [e]
    exact hu'
  exact ⟨i, (hc _).ink_law hf hd i (hi anchor), hi⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Fold
