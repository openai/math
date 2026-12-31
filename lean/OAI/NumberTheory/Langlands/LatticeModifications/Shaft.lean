module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesSnapshot
public import OAI.NumberTheory.Langlands.LatticeModifications.Beam.Beam
import OAI.NumberTheory.Langlands.PressureBook
import Mathlib.Tactic.Linarith

/-!
# Saturating a positive net

On bounded films one can take suprema of a directed family of plate
requests of bounded tail rank. If lowering is cofinal the filtered
union has flat profile, with through-windows forming a shaft.
No completeness or density assumption on films beyond length-completeness
is needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Set

variable {C : Ac} [Abel C] [EMeasured C] {X : C} {a : Shutter X}

namespace Snapshot

lemma film_le (x : Snapshot a) (t : ℝ) : x.film t ≤ x := (le_film.mp le_rfl).1

@[simp]
lemma lower_film (x : Snapshot a) (t : ℝ) : lower t (x.film t) = ⊥ :=
  (le_film.mp le_rfl).2

lemma film_mono {x y : Snapshot a} (h : x ≤ y) (t : ℝ) : x.film t ≤ y.film t :=
  le_film.mpr ⟨(film_le ..).trans h, lower_film ..⟩

lemma gap_bot (x : Snapshot a) : gap x ⊥ = rk x := by simp [gap]

lemma rk_nonneg (x : Snapshot a) : 0 ≤ rk x := ENNReal.toReal_nonneg

lemma film_width (x : Snapshot a) : Monotone x.film :=
  fun _ _ e => le_film.mpr ⟨film_le ..,
    le_bot_iff.mp ((lower_anti e _).trans (lower_film ..).le)⟩

lemma lower_film_add (x : Snapshot a) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    lower s (x.film (t+s)) = (lower s x).film t := by
  apply Snapshot.ext
  rw [val_lower, val_film, val_film, val_lower, a.add ht hs, Mor.ker_seq, Mor.push_inf_pull]

lemma gap_film_le (x y : Snapshot a) (t : ℝ) :
    gap (x.film t) (y.film t) ≤ gap x y := by
  have e : x.film t ⊓ y.film t = x.film t ⊓ y := Snapshot.ext (by
    rw [val_inf, val_inf, val_film, val_film]
    exact le_antisymm (inf_le_inf le_rfl inf_le_left)
      (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right))))
  apply le_trans _ (gap_mono_left (film_le x t) _)
  rw [gap, e, gap]

/-- Extend an inequality from arbitrarily close approximants. -/
lemma le_by_gap {x y : Snapshot a} (h : ∀ ε, 0 < ε → ∃ z ≤ y, gap x z ≤ ε) : x ≤ y := by
  apply gap_nonpos.mp
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨_, e, g⟩ := h ε he
  simpa using (gap_anti_right e x).trans g

end Snapshot

structure Shaft (a : Shutter X) where
  win : ℝ → Snapshot a
  rate : ℝ
  film {s t} : s ≤ t → (win t).film s = win s
  lowers {s t} : 0 ≤ s → 0 ≤ t → lower s (win (t+s)) = win t
  length {t} : 0 ≤ t → rk (win t) = t * rate

namespace Shaft

open Snapshot

variable (S : Shaft a)

lemma nonneg : 0 ≤ S.rate := by simpa [S.length zero_le_one] using Snapshot.rk_nonneg (S.win 1)

lemma mono : Monotone S.win := fun _ _ h => (S.film h).ge.trans (film_le ..)

lemma killed (t : ℝ) : lower t (S.win t) = ⊥ := by
  simpa only [S.film le_rfl] using lower_film (S.win t) t

lemma clip_eq {s t} (hs : 0 ≤ s) (hst : s ≤ t) : clip (S.win t) ⊥ s = s * S.rate := by
  rw [← rk_film, S.film hst, S.length hs]

/-- Inclusion at every width (or one sufficiently wide finite width
when `x` is killed). -/
def Holds (x : Snapshot a) : Prop := ∀ t, x.film t ≤ S.win t

lemma holds_win (t : ℝ) : S.Holds (S.win t) := by
  intro s
  rcases le_total s t with h | h
  · exact (S.film h).le
  · exact (film_le ..).trans (S.mono h)

namespace Holds

variable {S} {x y : Snapshot a}

lemma mono (h : S.Holds x) (e : y ≤ x) : S.Holds y := fun t => (film_mono e t).trans (h t)

lemma le (h : S.Holds x) {t : ℝ} (k : lower t x = ⊥) : x ≤ S.win t :=
  (le_film.mpr ⟨le_rfl, k⟩).trans (h t)

lemma tail (h : S.Holds x) : TailLE x ⊥ S.rate := by
  intro t ht
  rw [← rk_film, ← S.length ht.le]
  exact rk_mono (h t)

end Holds

structure Colimit (s : Set (Snapshot a)) : Prop where
  contains {x} : x ∈ s → S.Holds x
  approx (t ε) : 0 < ε → ∃ x ∈ s, gap (S.win t) (x.film t) < ε

lemma film_of_film (x : Snapshot a) {s t} (h : s ≤ t) : (x.film t).film s = x.film s :=
  le_antisymm (film_mono (film_le ..) _) (le_film.mpr ⟨film_width _ h, lower_film ..⟩)

variable {S} {s : Set (Snapshot a)}

lemma Colimit.rate_le (h : S.Colimit s) {r} (hr : ∀ x ∈ s, TailLE x ⊥ r) :
    S.rate ≤ r := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨x, hx, e⟩ := h.approx 1 ε he
  rw [gap, inf_eq_right.mpr (h.contains hx 1), S.length zero_le_one, one_mul, rk_film] at e
  have := hr x hx 1 one_pos
  linarith

theorem exists_colimit [ELengthComplete C] (ne : s.Nonempty) (dir : DirectedOn (· ≤ ·) s)
    (cof : ∀ x ∈ s, ∀ t, 0 ≤ t → ∃ y ∈ s, x ≤ lower t y)
    {r} (bd : ∀ x ∈ s, TailLE x ⊥ r) :
    ∃ S : Shaft a, S.Colimit s := by
  have win (t : ℝ) : ∃ y, (∀ x ∈ s, x.film t ≤ y) ∧
      ∀ ε, 0 < ε → ∃ x ∈ s, gap y (x.film t) < ε := by
    have dir' : DirectedOn (· ≤ ·) ((fun x => x.film t) '' s) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, xz, yz⟩ := dir x hx y hy
      exact ⟨_, mem_image_of_mem _ hz, film_mono xz t, film_mono yz t⟩
    have b (x) (h : x ∈ (fun x => x.film t) '' s) : rk x ≤ max t 1 * r := by
      obtain ⟨x, hx, rfl⟩ := h
      rw [rk_film]
      exact (clip_mono _ _ (le_max_left ..)).trans
        (bd x hx _ (one_pos.trans_le (le_max_right ..)))
    obtain ⟨y, hy, g⟩ := directed_rank_limit _ (ne.image _) dir' b isClosed_univ.isComplete (subset_univ _)
    refine ⟨y, fun x hx => hy (mem_image_of_mem _ hx), fun ε he => ?_⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := g ε he
    exact ⟨x, hx, e⟩
  choose w contains approx using win
  have least t {y} (h : ∀ x ∈ s, x.film t ≤ y) : w t ≤ y := by
    refine le_by_gap fun ε he => ?_
    obtain ⟨x, hx, e⟩ := approx t ε he
    exact ⟨_, h x hx, e.le⟩
  have film {v t} (h : v ≤ t) : (w t).film v = w v := by
    apply le_antisymm
    · refine le_by_gap fun ε he => ?_
      obtain ⟨x, hx, e⟩ := approx t ε he
      refine ⟨_, contains v x hx, ?_⟩
      rw [← film_of_film x h]
      exact (gap_film_le ..).trans e.le
    · exact least _ fun x hx => (film_of_film x h).ge.trans (film_mono (contains t x hx) _)
  have low {v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) : lower v (w (t+v)) = w t := by
    apply le_antisymm
    · refine le_by_gap fun ε he => ?_
      obtain ⟨x, hx, e⟩ := approx (t+v) ε he
      refine ⟨_, ?_, (gap_lower_le ..).trans e.le⟩
      rw [lower_film_add _ hv ht]
      exact (film_mono (lower_le ..) _).trans (contains t x hx)
    · apply least
      intro x hx
      obtain ⟨y, hy, h⟩ := cof x hx v hv
      exact (film_mono h t).trans ((lower_film_add y hv ht).ge.trans
        (lower_mono v (contains (t+v) y hy)))
  have cmp {v t : ℝ} (hv : 0 < v) (ht : 0 < t) : rk (w t) ≤ t * (rk (w v) / v) := by
    have h := TailLE_of_lower (w (t+v)) ⊥ hv _ ht
    rw [low hv.le ht.le, ← rk_film, film le_rfl, ← rk_film,
      film (le_add_of_nonneg_left ht.le)] at h
    exact h
  have length {t : ℝ} (ht : 0 ≤ t) : rk (w t) = t * rk (w 1) := by
    rcases ht.eq_or_lt with rfl|ht
    · rw [← film (le_refl 0), rk_film]; simp
    apply le_antisymm
    · simpa using cmp one_pos ht
    · rw [mul_comm, ← le_div_iff₀ ht]
      simpa using cmp ht one_pos
  exact ⟨⟨w, _, film, low, length⟩, fun hx t => contains t _ hx, approx⟩

end Shaft

/-- Generating a shaft from a radial curve of pressure beams, at
order `b`. -/
def Shaft.Jet (S : Shaft a) (D : ℝ → Beam (Snapshot a)) (b : ℝ) :=
  S.Colimit ((fun t => D t (t*b)) '' Ioi 0)

namespace Shaft

open Snapshot

variable {D : ℝ → Beam (Snapshot a)}

lemma exists_jet [ELengthComplete C] {b : ℝ}
    (radial : ∀ {s t}, 0 < s → s ≤ t → ∀ c, D s (s*c) ≤ D t (t*c))
    {r : ℝ} (bd : ∀ t, 0 < t → TailLE (D t (t*b)) ⊥ r) :
    ∃ S : Shaft a, S.Jet D b := by
  let G : Set (Snapshot a) := {x | ∃ t, 0 < t ∧ ∃ c, c < b ∧ D t (t*c) = x}
  have ne : G.Nonempty := ⟨_, _, one_pos, _, sub_lt_self b one_pos, rfl⟩
  have mono {t : ℝ} (ht : 0 < t) {c c' : ℝ} (h : c ≤ c') :
      D t (t*c) ≤ D t (t*c') :=
    (D t).mono (mul_le_mul_of_nonneg_left h ht.le)
  have dir : DirectedOn (· ≤ ·) G := by
    rintro _ ⟨t, ht, c, hc, rfl⟩ _ ⟨v, hv, d, hd, rfl⟩
    exact ⟨_, ⟨_, lt_max_of_lt_left ht, _, max_lt hc hd, rfl⟩,
      (mono ht (le_max_left ..)).trans (radial ht (le_max_left ..) _),
      (mono hv (le_max_right ..)).trans (radial hv (le_max_right ..) _)⟩
  have cof : ∀ x ∈ G, ∀ w, 0 ≤ w → ∃ y ∈ G, x ≤ lower w y := by
    rintro _ ⟨t, ht, c, hc, rfl⟩ w hw
    obtain ⟨d, cd, hd⟩ := exists_between hc
    let u := max t (w/(d-c))
    have tu : t ≤ u := le_max_left ..
    refine ⟨_, ⟨_, ht.trans_le tu, _, hd, rfl⟩, ?_⟩
    rw [Beam.lowers _ _ hw]
    refine (radial ht tu _).trans ((D _).mono ?_)
    have : w ≤ u*(d-c) := (div_le_iff₀ (sub_pos.mpr cd)).mp (le_max_right ..)
    rw [mul_sub] at this
    exact le_sub_comm.mp this
  have bd' : ∀ x ∈ G, TailLE x ⊥ r := by
    rintro _ ⟨_, ht, _, hc, rfl⟩
    exact (bd _ ht).le (mono ht hc.le) le_rfl
  obtain ⟨S, h⟩ := exists_colimit ne dir cof bd'
  refine ⟨S, ?_, ?_⟩
  · rintro _ ⟨t, ht : 0 < t, rfl⟩ w
    apply le_by_gap
    intro ε he
    obtain ⟨δ, d, de⟩ := exists_pos_mul_lt he r
    let x := D t (t*b)
    have gx : lower δ x ∈ G := by
      refine ⟨t, ht, _, sub_lt_self b (div_pos d ht), ?_⟩
      unfold x
      rw [Beam.lowers _ _ d.le, mul_sub, mul_div_cancel₀ _ ht.ne']
    refine ⟨_, h.contains gx w, (gap_film_le ..).trans ?_⟩
    have := bd t ht _ d
    rw [clip_eq_gap, sup_bot_eq] at this
    rw [mul_comm] at de
    exact this.trans de.le
  · intro w ε he
    obtain ⟨_, ⟨t, ht, c, hc, rfl⟩, e⟩ := h.approx w ε he
    exact ⟨_, ⟨t, ht, rfl⟩, lt_of_le_of_lt
      (gap_anti_right (film_mono (mono ht hc.le) w) _) e⟩

end Shaft

end OAI.NumberTheory.Langlands.LatticeModifications

