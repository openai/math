module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Reed.Degree

/-!
# Cutting the slope interval

Split along pieces of a layout, and glue additively. Echoes supported
on disjoint pieces have exact independence, even for different
precisions and temperatures.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open MeasureTheory Analysis.Langlands.Square MT

namespace Mesh

/-- Measurable part of the folding interval. -/
structure Piece (p : ℕ) (I : Set ℝ) : Prop where
  ms : MeasurableSet I
  sub : I ⊆ shell p

variable {p : ℕ} {I J : Set ℝ}

lemma piece_empty (p) : Piece p ∅ := ⟨.empty,Set.empty_subset _⟩

lemma all (p) : Piece p (shell p) := ⟨ms_shell p,Set.Subset.rfl⟩

lemma Piece.smaller (i : Piece p I) (m : MeasurableSet J) (s : J ⊆ I) : Piece p J :=
  ⟨m,s.trans i.sub⟩

lemma Piece.inter (i : Piece p I) (m : MeasurableSet J) : Piece p (I ∩ J) :=
  i.smaller (i.ms.inter m) Set.inter_subset_left

lemma Piece.union (i : Piece p I) (j : Piece p J) : Piece p (I ∪ J) :=
  ⟨i.ms.union j.ms,Set.union_subset i.sub j.sub⟩

lemma Piece.finite (i : Piece p I) : volume I ≠ ⊤ :=
  (measure_mono i.sub |>.trans_lt (lt_top_iff_ne_top.mpr (finite_shell p))).ne

lemma Piece.strip (i : Piece p I) {s : Cut} (m : MeasurableSet s) (t) :
    Strip p (Slots.plate I s t) :=
  .of_mask (Slots.mask_plate i.ms (i.sub.trans Set.Ico_subset_Icc_self) m t)
    (narrow_Icc (by rw [sub_zero]; rfl))
variable {α β : Type}

/-- Constant simple-function label on I. -/
def Flat (f : SimpleFunc ℝ α) (I : Set ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → f x = f y

lemma Flat.left {f : SimpleFunc ℝ α} {g : SimpleFunc ℝ β} (h : Flat (f.pair g) I) : Flat f I :=
  fun _ x _ y => congrArg Prod.fst (h x y)

lemma Flat.right {f : SimpleFunc ℝ α} {g : SimpleFunc ℝ β} (h : Flat (f.pair g) I) : Flat g I :=
  fun _ x _ y => congrArg Prod.snd (h x y)

lemma Flat.sub {f : SimpleFunc ℝ α} (h : Flat f I) (s : J ⊆ I) : Flat f J :=
  fun _ x _ y => h (s x) (s y)

/-- Binary partition induction over pieces of a layout. -/
@[elab_as_elim]
lemma divide (f : SimpleFunc ℝ α) {P : Set ℝ → Prop} (i : Piece p I)
    (nil : P ∅)
    (cube : ∀ U, Piece p U → U ⊆ I → ∀ x ∈ U, Flat f U → P U)
    (glue : ∀ U V, Piece p U → Piece p V → Disjoint U V → P U → P V → P (U ∪ V)) :
    P I :=
  Mosaic.divide f i.ms nil
    (fun U s m x hx k => cube U (i.smaller m s) s x hx
      (fun _ e _ d => (k _ e).trans (k _ d).symm))
    (fun U s m V t n => glue U V (i.smaller m s) (i.smaller n t))

end Mesh

namespace Slots

lemma plate_empty (s t) : plate ∅ s t = 0 := by ext; simp [plate]

lemma plate_bound (I s t z) : plate I s t z ≤ patch s (max t 0) z.1 := by
  classical
  simp [plate, patch, Set.indicator]
  split_ifs <;> simp_all

lemma plate_union (I J s t) : plate (I ∪ J) s t = plate I s t ⊔ plate J s t := by
  ext z
  by_cases hs : z.1 ∈ s
  · by_cases i : z.2 ∈ I <;> by_cases j : z.2 ∈ J <;> simp [plate, hs, i, j]
  · simp [plate, hs]

lemma plate_or (I s c t) : plate I (s ∪ c) t = plate I s t ⊔ plate I c t := by
  ext z
  by_cases hi : z.2 ∈ I
  · by_cases h : z.1 ∈ s <;> by_cases k : z.1 ∈ c <;> simp [plate,hi,h,k]
  · simp [plate,hi]

variable {I J : Set ℝ} {s c : Cut} {t u : ℝ}

lemma plate_le (sub : I ⊆ J) (le : s ≤ᵐ[ω] c) (tu : t ≤ max u 0) :
    plate I s t ≤ᵐ[rays] plate J c u := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae le] with z hz
  by_cases h : z ∈ s ×ˢ I
  · have g : z ∈ c ×ˢ J := ⟨hz h.1, sub h.2⟩
    rw [plate, plate, Set.indicator_of_mem h, Set.indicator_of_mem g]
    exact max_le tu (le_max_right ..)
  · rw [plate, Set.indicator_of_notMem h]
    exact plate_nonneg ..

lemma integral_plate (hi : MeasurableSet I) (m : MeasurableSet s) (t) :
    (∫ z, plate I s t z ∂rays) = ω.real s * volume.real I * max t 0 := by
  rw [plate, integral_indicator (m.prod hi), setIntegral_const]
  simp [Measure.real,rays]

lemma peel_plate (hu : 0 ≤ u) : peel u (plate I s t) = plate I s (t-u) := by
  classical
  ext z
  simp [peel,plate,Set.indicator]
  split <;> grind

end Slots

namespace Reed

open ArithmeticGeometry.Langlands

open Mesh NumberField Vox Slots
open scoped Echo.Console

variable {p : ℕ} [Fact p.Prime] {K : GField} {B : Bank} {mode : Mode} {O : Optic B p mode}
variable (R : Reed O) [Echo.Console B]
variable {s c : Cut} {t u : ℝ} {I J : Set ℝ}
variable {x y : AinfOrder p K} {P Q : Echo B.geo (𝓞 K)}

lemma note_empty (hx : Playable x) (s t) : R.noteAt K x s t ∅ = ⊥ := by
  rw [noteAt, plate_empty, listenAt, R.slot_zero hx, run_bot]

lemma note_mono (i : Piece p I) (j : Piece p J) (m : MeasurableSet s) (n : MeasurableSet c)
    (hy : Playable y) (sub : I ⊆ J) (le : s ≤ᵐ[ω] c) (tu : t ≤ max u 0) (d : x ∣ y) :
    R.noteAt K x s t I ≤ R.noteAt K y c u J :=
  (R.slot_dvd (i.strip m t) hy d _).trans
    (R.slot_mono hy (i.strip m t) (j.strip n u) (plate_le sub le tu) _)

lemma note_union (i : Piece p I) (j : Piece p J) (m : MeasurableSet s)
    (hx : Playable x) (t) :
    R.noteAt K x s t (I ∪ J) = R.noteAt K x s t I ⊔ R.noteAt K x s t J := by
  have h := (i.union j).strip m t
  rw [plate_union] at h
  rw [noteAt, listenAt, plate_union, R.slot_sup hx (i.strip m t) (j.strip m t) h]; rfl

lemma note_or (i : Piece p I) (m : MeasurableSet s) (n : MeasurableSet c)
    (hx : Playable x) (t) :
    R.noteAt K x (s ∪ c) t I = R.noteAt K x s t I ⊔ R.noteAt K x c t I := by
  have h := i.strip (m.union n) t
  rw [plate_or] at h
  rw [noteAt, listenAt, plate_or, R.slot_sup hx (i.strip m t) (i.strip n t) h]; rfl

omit [Echo.Console B] in
lemma note_len {d : ℝ} (i : Piece p I) (m : MeasurableSet s)
    (hx : R.Degree x d) (t) :
    (R.noteAt K x s t I).len = d * (ω.real s * volume.real I * max t 0) := by
  rw [noteAt, hx.len (i.strip m t), integral_plate i.ms m]

/-- Supported inside the amplified panel on these slopes, angles and temperatures. -/
def Sits (P : Echo B.geo (𝓞 K)) (s : Cut) (t : ℝ) (I : Set ℝ) : Prop :=
  ∃ n : ℕ, P ≤ R.noteAt K (p^n) s t I

lemma note_digit (i : Piece p I) (m : MeasurableSet s) (t) (n) (K : GField) :
    R.noteAt K (p^n) s t I = (R.sea K n (plate I s t)).run (mic p K) := by
  rw [noteAt, listenAt, R.slot_p _ (i.strip m t)]

lemma sits_note (i : Piece p I) (m : MeasurableSet s) (hx : Playable x) (t) :
    R.Sits (R.noteAt K x s t I) s t I := by
  obtain ⟨n,h⟩ := R.wet (i.strip m t) hx
  exact ⟨n, by rw [R.note_digit i m]; exact h _⟩

namespace Sits

variable {R}

lemma down (h : R.Sits Q s t I) (le : P ≤ Q) : R.Sits P s t I :=
  let ⟨n,d⟩ := h; ⟨n,le.trans d⟩

lemma up (h : R.Sits P s t I) (i : Piece p I) (j : Piece p J)
    (m : MeasurableSet s) (n : MeasurableSet c)
    (sub : I ⊆ J) (le : s ≤ᵐ[ω] c) (tu : t ≤ max u 0) : R.Sits P c u J :=
  let ⟨k,d⟩ := h
  ⟨k,d.trans (R.note_mono i j m n ((Playable.nat_p p K).pow k) sub le tu dvd_rfl)⟩

lemma wider (h : R.Sits P s t I) (i : Piece p I) (j : Piece p J)
    (m : MeasurableSet s) (sub : I ⊆ J) : R.Sits P s t J :=
  h.up i j m m sub .rfl (le_max_left ..)

lemma lit (h : R.Sits P s t I) (i : Piece p I) (m : MeasurableSet s) :
    P.Lit B s (max t 0) := by
  obtain ⟨k,d⟩ := h
  rw [R.note_digit i m] at d
  exact ((R.wall K k).lit (i.strip m t).toFrame m (le_max_right ..)
    (.of_forall (plate_bound I s t)) _).down d

lemma cofinal (h : R.Sits P s t I) (i : Piece p I) (m : MeasurableSet s) :
    ∀ᶠ n : ℕ in Filter.atTop, P ≤ R.noteAt K (p^n) s t I :=
  let ⟨k,d⟩ := h
  (Filter.eventually_ge_atTop k).mono fun n hn => d.trans
    (R.note_mono i i m m ((Playable.nat_p p K).pow n) .rfl .rfl
      (le_max_left ..) (pow_dvd_pow _ hn))

lemma sup (h : R.Sits P s t I) (g : R.Sits Q s t I)
    (i : Piece p I) (m : MeasurableSet s) : R.Sits (P ⊔ Q) s t I :=
  let ⟨n,hp,hq⟩ := ((h.cofinal i m).and (g.cofinal i m)).exists
  ⟨n,sup_le hp hq⟩

lemma disjoint (h : R.Sits P s t I) (g : R.Sits Q s t J)
    (i : Piece p I) (j : Piece p J) (m : MeasurableSet s)
    (d : Disjoint I J) : Disjoint P Q := by
  obtain ⟨n,hp,hq⟩ := ((h.cofinal i m).and (g.cofinal j m)).exists
  apply Disjoint.mono hp hq
  rw [disjoint_iff, ← Echo.len_eq_zero]
  have e := Echo.valuation (R.noteAt K (p^n) s t I) (R.noteAt K (p^n) s t J)
  have hd := (R.degree_p K).pow n
  rw [← R.note_union i j m hd.play, R.note_len (i.union j) m hd,
    R.note_len i m hd, R.note_len j m hd, measureReal_union d j.ms i.finite j.finite]
    at e
  linarith

end Sits

/-- Additive readings supported on pieces, with fixed measurable angle set and temperature. -/
structure Fabric (s : Cut) (t : ℝ) (ν : Set ℝ → Echo B.geo (𝓞 K)) : Prop where
  ms : MeasurableSet s
  sits {I : Set ℝ} : Piece p I → R.Sits (ν I) s t I
  union {I J : Set ℝ} : Piece p I → Piece p J → ν (I ∪ J) = ν I ⊔ ν J

namespace Fabric

variable {R} {ν μ : Set ℝ → Echo B.geo (𝓞 K)}

lemma sup (h : R.Fabric s t ν) (g : R.Fabric s t μ) :
    R.Fabric s t (fun I => ν I ⊔ μ I) where
  ms := h.ms
  sits i := (h.sits i).sup (g.sits i) i h.ms
  union i j := by rw [h.union i j, g.union i j, sup_sup_sup_comm]

variable (h : R.Fabric s t ν)
include h

lemma disjoint (i : Piece p I) (j : Piece p J) (d : Disjoint I J) :
    Disjoint (ν I) (ν J) := (h.sits i).disjoint (h.sits j) i j h.ms d

lemma empty : ν ∅ = ⊥ :=
  disjoint_self.mp (h.disjoint (piece_empty p) (piece_empty p) disjoint_bot_left)

lemma len_union (i : Piece p I) (j : Piece p J) (d : Disjoint I J) :
    (ν (I ∪ J)).len = (ν I).len + (ν J).len := by
  rw [h.union i j, ← Echo.valuation, disjoint_iff.mp (h.disjoint i j d),
    Echo.len_bot, add_zero]

lemma mono (i : Piece p I) (j : Piece p J) (sub : I ⊆ J) : ν I ≤ ν J :=
  sup_eq_right.mp ((h.union i j).symm.trans
    (congrArg ν (Set.union_eq_self_of_subset_left sub)))

lemma le_local {α : Type} (f : SimpleFunc ℝ α) (i : Piece p I)
    (g : ∀ U, Piece p U → U ⊆ I → ∀ x ∈ U, Flat f U → ν U ≤ P) :
    ν I ≤ P := by
  refine divide f i ?_ g ?_
  · rw [h.empty]; exact bot_le
  · intro _ _ i j _ a b; rw [h.union i j]; exact sup_le a b

lemma pull_local {α D : Type} [AddCommGroup D] (f : SimpleFunc ℝ α) (i : Piece p I)
    {a : D →+ 𝓞 K} {P : Echo B.geo D}
    (g : ∀ U, Piece p U → U ⊆ I → ∀ x ∈ U, Flat f U → (ν U).pull a ≤ P) :
    (ν I).pull a ≤ P := by
  refine divide f i ?_ g ?_
  · rw [h.empty, Echo.pull_bot]; exact bot_le
  · intro _ _ i j _ a b; rw [h.union i j, Echo.pull_sup]; exact sup_le a b

end Fabric

variable [BoxBranchAPI] (σ : K →+* Cp p) (w : SimpleFunc ℝ (Tags K.G)) (d : ℕ)

lemma mosaic_flat {a} (ha : a ∈ I) (h : Flat w I) (s t) :
    R.mosaic σ w d s t I = R.noteAt K (word σ (w a) d) s t I :=
  Mosaic.assemble_const w (fun _ => R.note_empty (play_word σ _ d) s t) (fun _ hx => h hx ha)

lemma fabric (m : MeasurableSet s) (t) :
    R.Fabric s t (R.mosaic σ w d s t) := by
  have hu {I J : Set ℝ} (i : Piece p I) (j : Piece p J) :
      R.mosaic σ w d s t (I ∪ J) = R.mosaic σ w d s t I ⊔ R.mosaic σ w d s t J :=
    Mosaic.assemble_union w i.ms j.ms fun _ _ _ mu mv sub sub' _ =>
      R.note_union (i.smaller mu sub) (j.smaller mv sub') m (play_word σ _ d) t
  refine ⟨m, ?_, hu⟩
  intro I i
  refine divide w i ?_ ?_ ?_
  · have z : R.mosaic σ w d s t ∅ = ⊥ :=
      Mosaic.assemble_nil w fun _ => R.note_empty (play_word σ _ d) s t
    exact ⟨0,z.trans_le bot_le⟩
  · intro U u _ a ha h
    rw [R.mosaic_flat σ w d ha h]
    exact R.sits_note u m (play_word σ _ d) t
  · intro U V u v _ l r
    rw [hu u v]
    exact (l.wider u (u.union v) m Set.subset_union_left).sup
      (r.wider v (u.union v) m Set.subset_union_right) (u.union v) m

lemma mosaic_lit (m : MeasurableSet s) (t) (i : Piece p I) :
    (R.mosaic σ w d s t I).Lit B s (max t 0) :=
  ((R.fabric σ w d m t).sits i).lit i m

lemma mosaic_le_local {v : SimpleFunc ℝ (Tags K.G)} {e}
    (i : Piece p I) (m : MeasurableSet s) (n : MeasurableSet c)
    (h : ∀ U, Piece p U → U ⊆ I → ∀ a ∈ U, Flat w U → Flat v U →
      R.noteAt K (word σ (w a) d) s t U ≤ R.noteAt K (word σ (v a) e) c u U) :
    R.mosaic σ w d s t I ≤ R.mosaic σ v e c u I := by
  refine (R.fabric σ w d m t).le_local (w.pair v) i ?_
  intro U j sub a ha l
  refine le_trans ?_ ((R.fabric σ v e n u).mono j i sub)
  rw [R.mosaic_flat σ w d ha l.left, R.mosaic_flat σ v e ha l.right]
  exact h U j sub a ha l.left l.right

lemma mosaic_mono {v : SimpleFunc ℝ (Tags K.G)} {e}
    (i : Piece p I) (m : MeasurableSet s) (n : MeasurableSet c)
    (hw : ∀ a ∈ I, w a ≤ v a) (hd : d ≤ e) (le : s ≤ᵐ[ω] c) (tu : t ≤ max u 0) :
    R.mosaic σ w d s t I ≤ R.mosaic σ v e c u I :=
  R.mosaic_le_local σ w d i m n fun _ j sub a ha _ _ =>
    R.note_mono j j m n (play_word σ _ _) .rfl le tu (word_dvd σ (hw a (sub ha)) hd)

lemma mosaic_fits {D : Type} [AddCommGroup D] [Finite D] {b : 𝓞 K →+ D}
    (i : Piece p I) (m : MeasurableSet s) (hb : Function.Surjective b)
    (h : ∀ U, Piece p U → U ⊆ I → ∀ a ∈ U, Flat w U →
      (R.noteAt K (word σ (w a) d) s t U).Fits b) :
    (R.mosaic σ w d s t I).Fits b := by
  have f := R.fabric σ w d m t
  refine divide w i ?_ ?_ ?_
  · rw [f.empty, Echo.Caliper.fits hb]
    exact fun _ _ _ _ => Echo.reads_bot
  · intro U j sub a ha l
    rw [R.mosaic_flat σ w d ha l]
    exact h U j sub a ha l
  · intro _ _ i j _ a b; rw [f.union i j]; exact a.sup b

lemma mosaic_stable (i : Piece p I) (m : MeasurableSet s) (t) (a : 𝓞 K) :
    (R.mosaic σ w d s t I).pull (.mulLeft a) ≤ R.mosaic σ w d s t I := by
  have f := R.fabric σ w d m t
  refine f.pull_local w i ?_
  intro U j sub b hb l
  refine le_trans ?_ (f.mono j i sub)
  rw [R.mosaic_flat σ w d hb l]
  exact R.listen_stable (j.strip m t) (play_word σ _ d) a

lemma mosaic_or (i : Piece p I) (m : MeasurableSet s) (n : MeasurableSet c) (t) :
    R.mosaic σ w d (s ∪ c) t I = R.mosaic σ w d s t I ⊔ R.mosaic σ w d c t I := by
  unfold mosaic Mosaic.assemble
  rw [← Finset.sup_sup]
  exact Finset.sup_congr rfl fun _ _ =>
    R.note_or (i.inter (w.measurableSet_fiber _)) m n (play_word σ _ d) t

lemma mosaic_drop (i : Piece p I) (m : MeasurableSet s) (t) (hu : 0 ≤ u) :
    (R.mosaic σ w d s t I).drop u = R.mosaic σ w d s (t-u) I := by
  have f := R.fabric σ w d m
  refine divide w i ?_ ?_ ?_
  · rw [(f _).empty, (f _).empty, Echo.bot_drop hu]
  · intro U j _ a ha l
    rw [R.mosaic_flat σ w d ha l, R.mosaic_flat σ w d ha l, noteAt, noteAt,
      R.listen_drop (j.strip m t) (play_word σ _ d) hu, peel_plate hu]
  · intro _ _ i j _ a b
    rw [(f _).union i j, Echo.sup_drop _ _ hu, (f _).union i j, a, b]

variable [O.OK]

lemma mosaic_len (i : Piece p I) (m : MeasurableSet s) (t) :
    (R.mosaic σ w d s t I).len =
      ( (∫ x in I, ((w x).card:ℝ)) + d * Module.finrank ℚ K * volume.real I ) *
      ω.real s * max t 0 := by
  have hi {U : Set ℝ} (u : Piece p U) : IntegrableOn (fun x => ((w x).card:ℝ)) U := by
    have := Fact.mk (lt_top_iff_ne_top.mpr u.finite)
    exact (w.map (fun t => (t.card:ℝ))).integrable_of_isFiniteMeasure (μ := volume.restrict U)
  have f := R.fabric σ w d m t
  refine divide w i ?_ ?_ ?_
  · simp [f.empty, Echo.len_bot]
  · intro U j _ a ha l
    have e : (∫ x in U, ((w x).card:ℝ)) = ∫ _x in U, ((w a).card:ℝ) :=
      setIntegral_congr_fun j.ms (fun _ hx => by rw [l hx ha])
    rw [R.mosaic_flat σ w d ha l, R.note_len j m (R.degree_word σ _ d),
      e, setIntegral_const, smul_eq_mul]
    ring
  · intro _ _ i j h a b
    rw [f.len_union i j h, a,b, setIntegral_union h j.ms (hi i) (hi j),
      measureReal_union h j.ms i.finite j.finite]
    ring

lemma mosaic_trim (i : Piece p I) (m : MeasurableSet s) (t) (hu : 0 ≤ u) :
    (R.mosaic σ w d s t I).trim u = R.mosaic σ w d s (min t u) I := by
  symm
  refine Echo.eq_of_le_len (Echo.le_trim (R.mosaic_mono σ w d i m m (fun _ _ => le_rfl)
    le_rfl .rfl ((min_le_left ..).trans (le_max_left ..)))
    ((R.mosaic_lit σ w d m _ i).facts.bound.up (max_le (min_le_right ..) hu))) ?_
  have k := Echo.Cuts.split (R.mosaic σ w d s t I) hu
  rw [R.mosaic_drop σ w d i m t hu, R.mosaic_len σ w d i m, R.mosaic_len σ w d i m,
    show max t 0 = max (min t u) 0 + max (t-u) 0 by grind, mul_add] at k
  rw [R.mosaic_len σ w d i m]
  linarith

end Reed
end OAI.NumberTheory.Langlands.WeightMonodromy
