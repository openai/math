module

public import OAI.NumberTheory.Langlands.Prism.Prism
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Energy
import OAI.NumberTheory.Langlands.PrismStrip
import Mathlib.Tactic.LinearCombination

/-!
# Terminal triangles in a bounded window

We bound length increments along the age rail instead of integrating
age scores. This gives a quick proof also for comparing triangles around
different legs or blocks.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open Set

variable {L : Type*} [CompleteLattice L] [Ranked L]

/-- A strip with storage capacity C and clocks. Width D, k
the length coefficient (if rank normalized in width, k is u/D).
A common clock `p`. -/
structure Bank (p r : ℝ → L) (D C k : ℝ) : Prop where
  P : Monotone p
  start : p 0 = ⊥
  stop : p D = ⊤
  D₀ : 0 ≤ D
  C₀ : 0 ≤ C
  k₀ : 0 ≤ k
  mono : MonotoneOn r (Icc 0 C)
  zero : r 0 = ⊥
  fill {s h} : s ∈ Icc 0 C → h ∈ Icc 0 D → rk (r s ⊓ p h) = k * h * s

namespace Bank

section

variable (p r : ℝ → L) (C : ℝ)

/-- Triangle with slope d, height y. -/
def tri (d y : ℝ) : L :=
  ⨆ s ∈ Icc (0 : ℝ) C, r s ⊓ p (y - d * s)

/-- Upper boundary condition with slope d and height y. -/
def Upper (d y : ℝ) (X : L) : Prop :=
  ∀ s ∈ Icc 0 C, X ≤ r s ⊔ p (y - d * s)

/-- Crossing criterion through slope d. -/
def Cross (r' : ℝ → L) (D d : ℝ) : Prop :=
  ∀ s t a b, 0 ≤ s → s ≤ t → t ≤ C →
    0 ≤ a → a < b → b ≤ D → b - a ≤ d * (t-s) →
    r s ⊓ p b ≤ r' t ⊔ p a

end


variable {p r r' : ℝ → L} {D C k s t a b d d' y : ℝ}
variable (h : Bank p r D C k)

include h

lemma bottom (ha : a ≤ 0) : p a = ⊥ :=
  bot_unique ((h.P ha).trans_eq h.start)

lemma ratchet (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ C) : r s ≤ r t :=
  h.mono ⟨hs,hst.trans ht⟩ ⟨hs.trans hst,ht⟩ hst

lemma tri_mono (d) : Monotone (tri p r C d) :=
  fun _ _ e => iSup_mono fun _ => iSup_mono fun _ =>
    inf_le_inf le_rfl (h.P (sub_le_sub_right e _))

lemma tri_zero : tri p r C 0 0 = ⊥ := by simp [tri, h.start]

omit h [Ranked L] in
lemma le_tri (hs : s ∈ Icc 0 C) : r s ⊓ p (y - d*s) ≤ tri p r C d y :=
  le_iSup₂_of_le s hs le_rfl

lemma tri_le (d y) : tri p r C d y ≤ r C :=
  iSup₂_le fun _ hs => inf_le_left.trans (h.ratchet hs.1 hs.2 le_rfl)

lemma upper (hd : 0 ≤ d) (y : ℝ) : Upper p r C d y (tri p r C d y) := by
  intro s hs
  refine iSup₂_le fun t ht => ?_
  rcases le_total t s with l|l
  · exact le_sup_of_le_left (inf_le_left.trans (h.mono ht hs l))
  exact le_sup_of_le_right (inf_le_right.trans (h.P
    (sub_le_sub_left (mul_le_mul_of_nonneg_left l hd) _)))

lemma cross_upper (g : Cross p r' C r D d) {u} (hu : 0 ≤ u) (hud : u ≤ d) (hy : y ≤ D) :
    Upper p r C u y (tri p r' C u y) := by
  intro t ht
  refine iSup₂_le fun s hs => ?_
  let a := max 0 (y - u*t)
  have e : p a = p (y - u*t) := by
    rcases le_total 0 (y-u*t) with h'|h'
    · rw [show a = _ from max_eq_right h']
    rw [show a = _ from max_eq_left h', h.start, h.bottom h']
  rw [← e]
  rcases le_or_gt (y-u*s) a with e|e
  · exact le_sup_of_le_right (inf_le_right.trans (h.P e))
  have l : s ≤ t := by
    by_contra! k
    exact e.not_ge ((sub_le_sub_left (mul_le_mul_of_nonneg_left k.le hu) y).trans
      (le_max_right ..))
  refine g _ _ _ _ hs.1 l ht.2 (le_max_left ..) e
    ((sub_le_self _ (mul_nonneg hu hs.1)).trans hy) ?_
  have z : y - u*t ≤ a := le_max_right ..
  linear_combination mul_le_mul_of_nonneg_right hud (sub_nonneg.mpr l) +
    z

variable {X : L}

lemma gate_gap (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ C) (ha : a ≤ D) :
    gap (r t ⊓ p a) (r s) = k * max a 0 * (t-s) := by
  rcases le_total a 0 with ha'|ha'
  · simp [h.bottom ha', max_eq_right ha']
  rw [max_eq_left ha', gap, inf_right_comm, inf_eq_right.mpr (h.ratchet hs hst ht),
    h.fill ⟨hs.trans hst, ht⟩ ⟨ha',ha⟩, h.fill ⟨hs,hst.trans ht⟩ ⟨ha',ha⟩, mul_sub]

lemma gain_gap (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ C) :
    rk (r t ⊓ X) - rk (r s ⊓ X) = gap (r t ⊓ X) (r s) := by
  rw [gap, inf_right_comm, inf_eq_right.mpr (h.ratchet hs hst ht)]

lemma gain_ge (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ C) (ha : a ≤ D)
    (hx : r t ⊓ p a ≤ X) :
    k * max a 0 * (t-s) ≤ rk (r t ⊓ X) - rk (r s ⊓ X) := by
  rw [← h.gate_gap hs hst ht ha, h.gain_gap hs hst ht]
  exact gap_mono_left (le_inf inf_le_left hx) _

lemma gain_le (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ C) (ha : a ≤ D)
    (hx : X ≤ r s ⊔ p a) :
    rk (r t ⊓ X) - rk (r s ⊓ X) ≤ k * max a 0 * (t-s) := by
  rw [← h.gate_gap hs hst ht ha, h.gain_gap hs hst ht, gap_eq, gap_eq]
  apply sub_le_sub_right
  apply rk_mono
  refine sup_le ((inf_le_inf le_rfl hx).trans ?_) le_sup_right
  rw [sup_comm (r s), inf_sup_assoc_of_le _ (h.ratchet hs hst ht)]

variable [CutOK L]

/-- Area guarantee, even for a prefix storage intersection. -/
theorem area (hd : 0 ≤ d) (hy : y ≤ D) (hb : b ∈ Icc 0 C)
    (hx : ∀ t ∈ Icc 0 b, r t ⊓ p (y - d*t) ≤ X) :
    k * (y*b - d/2 * b^2) ≤ rk (r b ⊓ X) := by
  let f t := rk (r t ⊓ X) - k * (y*t - d/2 * t^2)
  suffices 0 ≤ f b by exact sub_nonneg.mp this
  rw [show (0:ℝ) = f 0 by simp [f,h.zero]]
  refine le_of_costed_drop _ (fun t => -(k*d/2)*t) hb.1 ?_
  intro s t hs l ht
  have ht' : t ∈ Icc 0 b := ⟨hs.trans l.le,ht⟩
  have le : y-d*t ≤ D := (sub_le_self _ (mul_nonneg hd ht'.1)).trans hy
  have g := h.gain_ge hs l.le (ht.trans hb.2) le (hx t ht')
  have e := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_left (y-d*t) 0) h.k₀) (sub_nonneg.mpr l.le)
  unfold f
  linear_combination g + e

lemma tri_area (hd : 0 ≤ d) (hy : y ≤ D) (hb : b ∈ Icc 0 C) :
    k * (y*b - d/2 * b^2) ≤ rk (r b ⊓ tri p r C d y) :=
  h.area hd hy hb fun _ ht => le_tri ⟨ht.1,ht.2.trans hb.2⟩

/-- Extra storage to include a triangle or any piece under an
advanced upper boundary. -/
lemma spill (hd : 0 ≤ d) {σ F} (hσ : 0 ≤ σ) (hf : F ∈ Icc 0 C)
    (hy : y + σ*F ≤ D) (hx : X ≤ r C)
    (hu : Upper p r C (d+σ) (y+σ*F) X) :
    gap X (tri p r C d y) ≤ k/2 * σ * F^2 := by
  let T := tri p r C d y
  let Z := X ⊔ T
  let g t := rk (r t ⊓ Z) - rk (r t ⊓ T)
  let e (s : ℝ) := max (σ*(F-s)) 0
  have hy' : y ≤ D := (le_add_of_nonneg_right (mul_nonneg hσ hf.1)).trans hy
  have step s t (hs : 0 ≤ s) (l : s ≤ t) (ht : t ≤ C) :
      g t - g s ≤ k * (e s + d*(t-s)) * (t-s) := by
    let a := y - d*s + e s
    have ea : a = max (y+σ*F - (d+σ)*s) (y-d*s) := by
      unfold a e
      rw [add_max, add_zero]
      congr 1
      ring
    have ha : a ≤ D := ea ▸ max_le
      ((sub_le_self _ (mul_nonneg (add_nonneg hd hσ) hs)).trans hy)
      ((sub_le_self _ (mul_nonneg hd hs)).trans hy')
    have hs' : s ∈ Icc 0 C := ⟨hs,l.trans ht⟩
    have bound : Z ≤ r s ⊔ p a := sup_le
      ((hu s hs').trans (sup_le_sup le_rfl (h.P (ea ▸ le_max_left ..))))
      ((h.upper hd _ s hs').trans (sup_le_sup le_rfl (h.P (ea ▸ le_max_right ..))))
    have low : y - d*t ≤ D := (sub_le_self _ (mul_nonneg hd (hs.trans l))).trans hy'
    have lb := h.gain_ge (X := T) hs l ht low (le_tri ⟨hs.trans l, ht⟩)
    have delta : max a 0 ≤ max (y-d*t) 0 + (e s + d*(t-s)) := max_le
      (by unfold a; linear_combination le_max_left (y-d*t) 0)
      (add_nonneg (le_max_right ..)
        (add_nonneg (le_max_right ..) (mul_nonneg hd (sub_nonneg.mpr l))))
    have cost := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left delta h.k₀) (sub_nonneg.mpr l)
    unfold g
    linear_combination h.gain_le hs l ht ha bound + lb + cost
  rw [gap_eq]
  have ht := h.tri_le d y
  rw [show rk (X ⊔ T) - rk T = g C by
    unfold g; rw [inf_eq_right.mpr (show Z ≤ r C from sup_le hx ht),
      inf_eq_right.mpr ht]]
  have final : -g F ≤ -g C := by
    refine le_of_costed_drop (fun t => -g t) (fun t => -(k*d)*t) hf.2 ?_
    intro s t hs l ht
    have q := step s t (hf.1.trans hs) l.le ht
    have es : e s = 0 := max_eq_right
      (mul_nonpos_of_nonneg_of_nonpos hσ (sub_nonpos.mpr hs))
    rw [es] at q
    linear_combination q
  refine (neg_le_neg_iff.mp final).trans ?_
  let f t := k*σ*(t*F-t^2/2) - g t
  have first : f 0 ≤ f F := by
    refine le_of_costed_drop _ (fun t => -(k*(σ/2+d))*t) hf.1 ?_
    intro s t hs l ht
    have q := step s t hs l.le (ht.trans hf.2)
    have es : e s = σ*(F-s) :=
      max_eq_left (mul_nonneg hσ (sub_nonneg.mpr (l.le.trans ht)))
    rw [es] at q
    unfold f
    linear_combination q
  rw [show f 0 = 0 by simp [f,g,h.zero]] at first
  unfold f at first
  linear_combination first

lemma through (g : Cross p r' C r D d) {u} (hu : 0 ≤ u) (hud : u ≤ d)
    (hy : y ≤ D) (hw : y ≤ u*C) :
    tri p r' C u y ≤ tri p r C u y := by
  have v := h.cross_upper g hu hud hy
  have t := v C ⟨h.C₀, le_rfl⟩
  rw [h.bottom (sub_nonpos.mpr hw), sup_bot_eq] at t
  have e := h.spill hu le_rfl (left_mem_Icc.mpr h.C₀) (by simpa using hy) t
    (by simpa using v) (y := y)
  simpa using e

end Bank

open Bank

/-- A forest of synchronized strips. -/
structure Banks {J : Type} (p : ℝ → L) (r : J → ℝ → L)
    (D C k : ℝ) (d : J → J → ℝ) : Prop where
  cap : Cap d
  bank i : Bank p (r i) D C k
  fits i : d i i * C ≤ D
  cross i j : Cross p (r i) C (r j) D (d i j)

variable {J : Type} {p : ℝ → L} {r : J → ℝ → L}
    {D C k : ℝ} {d : J → J → ℝ}

theorem Banks.moves [CutOK L] (h : Banks p r D C k d) :
    Cap.Moves d (fun i => tri p (r i) C) C k where
  zero i := (h.bank i).tri_zero
  common i j _ _ ht l _ hw := by
    have hy := hw.trans ((mul_le_mul_of_nonneg_right (l.trans (h.cap.diag _ _))
      (h.bank i).C₀).trans (h.fits _))
    exact le_antisymm ((h.bank j).through (h.cross i j) ht l hy hw)
      ((h.bank i).through (h.cross j i) ht (l.trans_eq (h.cap.symm ..)) hy hw)
  advance i s t y F hs l ht _ hw f f' := by
    have q := (mul_le_mul_of_nonneg_right ht (h.bank i).C₀).trans (h.fits i)
    refine (h.bank i).spill hs (sub_nonneg.mpr l.le) ⟨f,f'⟩ ?_ ((h.bank i).tri_le ..) ?_
    · linear_combination hw + mul_le_mul_of_nonneg_left f' (sub_nonneg.mpr l.le) + q
    rw [add_sub_cancel]
    exact (h.bank i).upper (hs.trans l.le) _

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

open Set

variable {L : Type*} [CompleteLattice L] [Ranked L]

/-- Age rail in a generic lattice. -/
structure Rail (r : ℝ → L) (C u : ℝ) : Prop where
  mono : MonotoneOn r (Icc 0 C)
  rank {s} : s ∈ Icc 0 C → rk (r s) = u * s

variable {r r' : ℝ → L} {C u : ℝ}
variable {X : Type*} [Lattice X] [Ranked X] [BT X] {o : X}

variable (R : Prism L o)

lemma gate_val (D : PosReal) (x : L) {t : ℝ} (ht : t ∈ Icc 0 (D:ℝ)) :
    (R.rect D x ⊓ BTWin.pref o D t).val.val = R.strip 0 t x := by
  rw [Weight.val_inf, RankIcc.val_inf, ← R.strip_zero, BTWin.val_val_pref _ ht.1 ht.2,
    R.inf_strip_right ht.1 ht.2]

lemma gate_len (D : PosReal) (x : L) {t : ℝ} (ht : t ∈ Icc 0 (D:ℝ)) :
    (D:ℝ) * rk (R.rect D x ⊓ BTWin.pref o D t) = rk x * t := by
  rw [BTWin.len_eq, gate_val R _ _ ht, R.rk_strip ht.1, shift_zero]; ring

variable [RankCC X]

lemma Rail.bank (hr : Rail r C u) (hc : 0 ≤ C) (hu : 0 ≤ u) (D : PosReal) :
    Bank (BTWin.pref o D) (R.rect D ∘ r) D C (u / D) where
  P := (BTWin.system o).pref_mono D
  start := (BTWin.system o).pref_zero D
  stop := (BTWin.system o).pref_full D
  D₀ := D.property.le
  C₀ := hc
  k₀ := div_nonneg hu D.property.le
  mono _ hs _ ht l := R.rect_mono D (hr.mono hs ht l)
  zero := by
    refine (eq_of_le_of_rk_ge bot_le ?_).symm
    rw [Function.comp_apply, R.rk_rect, hr.rank (left_mem_Icc.mpr hc), mul_zero]
    exact rk_nonneg _
  fill {s t} hs ht := by
    apply mul_left_cancel₀ D.property.ne'
    rw [Function.comp_apply, gate_len R _ _ ht, hr.rank hs]
    rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ D.property.ne']
    ring

/-- Crossing of age strips in all windows through allowed width.
This uses actual-age width (not rank). -/
def Cross (R : Prism L o) (r r' : ℝ → L) (C d : ℝ) : Prop :=
  ∀ (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ C →
    ∀ w : PosReal, w.val ≤ d*(t-s) → R.rect w (r s) ≤ R.rect w (r' t)

variable {R}

lemma Cross.bank {d : ℝ} (g : Cross R r r' C d) (D : PosReal) :
    Bank.Cross (BTWin.pref o D) (R.rect D ∘ r) C (R.rect D ∘ r') D d := by
  intro s t a b hs l ht ha hab hb hw
  rw [Function.comp_apply, Function.comp_apply, BTWin.le_def, Weight.val_sup, RankIcc.val_sup,
    BTWin.val_val_pref _ ha (hab.le.trans hb), Weight.val_inf, RankIcc.val_inf,
    BTWin.val_val_pref _ (ha.trans hab.le) hb, ← R.strip_zero, ← R.strip_zero]
  calc
    _ ≤ R.strip a b (r s) := by
      rw [← R.strip_subinterval ha hab.le hb]
      exact le_sup_left
    _ ≤ R.strip a b (r' t) := by
      rw [R.strip_of_pos hab, R.strip_of_pos hab]
      exact shift_mono (BTWin.le_def.mp (g s t hs l ht _ hw)) le_rfl
    _ ≤ _ := by
      rw [← R.strip_subinterval ha hab.le hb]
      exact sup_le_sup inf_le_left le_rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
