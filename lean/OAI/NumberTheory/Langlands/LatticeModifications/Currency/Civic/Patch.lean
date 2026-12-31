module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic.Course
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Pair

/-! # Interior for paid launches

In any neighborhood of the reference point's label in rational
width-yaw coordinates, the launch labels are dense on some open set.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic

open Supply PIT Cuisine Tide XP Lab Filter Topology

set_option autoImplicit false

section

variable {F : Face} {p : Bay F} {a : ℚ}

abbrev xy (F : Face) (x : Qty) (y : ℚ) :=
  duo (fun i : F => x i) y

abbrev Launch.label {c : Course p a} {d : ℕ} (l : Launch c d) := xy F l.x l.y

variable (c : Course p a) (s : p.Sound) (ha : 0 < a)

abbrev base := xy F c.w 0

include s ha in
lemma clears {x y} (nn : 0 ≤ y)
    {e : ℚ} (pos : 0 < e) (wx : p.Wide (x - (y+e) • c.v)) :
    Clears c x y := by
  refine ⟨?_, _, pos, wx⟩
  have start : Aim p.Wide p a _ 0 := .free wx s ha wx.1.nonneg wx.2
  have pos' := add_pos_of_nonneg_of_pos nn pos
  have h := start.advance ((c.interior.smul pos').raise s wx) nn
    ((le_add_of_nonneg_right pos.le).trans (c.live pos').le)
  simpa using h

include s ha in
lemma clears_direct {t : ℚ} (nn : 0 ≤ t) : Clears c (c.w + t • c.v) 0 := by
  obtain ⟨e, pos, we⟩ := c.room
  apply clears c s ha le_rfl (add_pos_of_nonneg_of_pos nn pos)
  simpa [add_smul, ← sub_sub] using we

variable (d : ℕ)
private abbrev V (F : Face) := Option F → ℚ

private def move (z : V F) : Qty :=
  fun i => if h : i ∈ F then z (some ⟨i, h⟩) else 0

include s ha in
private lemma moves (k : ℚ) :
    ∀ᶠ z : V F in 𝓝 0, 0 ≤ z none →
      Clears c (c.w + k • move z) (z none) := by
  obtain ⟨e, pos, we⟩ := c.room
  have pos2 := half_pos pos
  let shift (z : V F) := k • move z + (e/2 - z none) • c.v
  have good (i : F) : ∀ᶠ z in 𝓝 0, 0 < shift z i := by
    simp [shift, move]
    exact ContinuousAt.eventually_lt continuousAt_const (by fun_prop)
      (by simpa using mul_pos pos2 (c.interior.pos _ i.property))
  filter_upwards [eventually_all.mpr good] with z hz nn
  apply clears c s ha nn pos2
  have ok : Interior F (shift z) :=
    ⟨fun i hi => by simp [shift, move, hi, c.interior.support i hi], fun _ hi => hz ⟨_, hi⟩⟩
  convert ok.raise s we using 1
  dsimp [shift]
  module

private def displacements : Set (V F) :=
  (fun r => duo r.1 r.2) '' (c.hops ×ˢ (c.m.points : Set ℚ))

variable {N : Set (Option F → ℚ)}

include s ha in
private lemma realize (nb : N ∈ 𝓝 (base c)) :
    ∀ᶠ z in 𝓝 0, z ∈ displacements c → (∀ i, z i ∈ Set.Ioo 0 c.ε) →
      base c + z ∈ N ∩ Set.range (Launch.label (c := c) (d := d)) := by
  have add : Tendsto (base c + ·) (𝓝 0) (𝓝 (base c)) := by
    simpa using (show Continuous (base c + ·) by fun_prop).tendsto (0 : V F)
  have go := moves c s ha
  filter_upwards [add.eventually nb, go 1, go 0, go (-(d:ℚ))]
    with z mem ok dir prev mesh pos
  have nn := (pos none).1.le
  obtain ⟨⟨v, y⟩, ⟨hop, paid⟩, rfl⟩ := mesh
  let u := duo v y
  refine ⟨mem, ⟨c.w + move u, y, by simpa using ok nn, .inr
    ⟨paid, pos none, by simpa using dir nn, _, rfl, ?_, ?_, ?_,
      by simpa [sub_eq_add_neg] using prev nn⟩⟩, ?_⟩
  · exact ⟨fun i hi => by simp [move, hi], fun i hi =>
      by simpa [move, hi, u] using (pos (some ⟨i, hi⟩)).1⟩
  · intro i hi
    simpa [move, hi, u] using (pos (some ⟨i, hi⟩)).2
  · simpa [move, u] using hop
  · simp [Launch.label, base, xy, move, u]
    rfl

private lemma dense : Dense (displacements c) := by
  have surj : Function.Surjective (fun r => duo r.1 r.2 : (F → ℚ) × ℚ → V F) :=
    fun z => ⟨⟨_, _⟩, duo_ext z⟩
  refine surj.denseRange.dense_image (continuous_pi ?_) (c.dense.prod c.m.dense)
  rintro (_ | i)
  · exact continuous_snd
  · exact (continuous_apply i).comp continuous_fst

include s ha in
lemma patch (nb : N ∈ 𝓝 (base c)) :
    (interior (closure (qr '' (N ∩ Set.range (Launch.label (c := c) (d := d)))))).Nonempty := by
  obtain ⟨U, good, op, z⟩ := mem_nhds_iff.mp (realize c s ha d nb)
  let Q := U ∩ {z | ∀ i, z i ∈ Set.Ioo 0 c.ε}
  have qo : IsOpen Q := by
    refine op.inter ?_
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  have qn : Q.Nonempty := by
    have small : Tendsto (fun x : ℚ => fun _ : Option F => x) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_pi (fun _ => continuous_id)).tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨_, h, pos⟩ := ((small.eventually (op.mem_nhds z)).and (Ioo_mem_nhdsGT c.pos)).exists
    exact ⟨_, h, fun _ => pos⟩
  -- Q in displacement coordinates is the preimage of a real open set
  let a := Homeomorph.addLeft (base c)
  have qi : IsInducing (qr (ι := Option F)) :=
    .piMap fun _ => Rat.isEmbedding_coe_real.isInducing
  obtain ⟨B, bo, be⟩ := (qi.comp a.isInducing).isOpen_iff.mp qo
  have bn : B.Nonempty := by
    rw [← be] at qn
    exact ⟨_, qn.choose_spec⟩
  refine bn.mono (bo.subset_interior_iff.mpr ?_)
  have qd : DenseRange (qr (ι := Option F)) := .piMap fun _ => Rat.denseRange_cast
  have dd := (qd.comp a.surjective.denseRange qi.continuous).dense_image
    (qi.continuous.comp a.continuous) (dense c)
  intro r hr
  refine closure_mono ?_ (bo.inter_closure ⟨hr, dd r⟩)
  rintro _ ⟨b, w, wd, rfl⟩
  have wq : w ∈ Q := by rw [← be]; exact b
  exact ⟨_, good wq.1 wd wq.2, rfl⟩

include s ha in
lemma straight [Pair.GridAPI] (nb : N ∈ 𝓝 (base c)) :
    ∃ q : Stride c.m d, q.span < c.ε ∧ q.plate.Ready (Pair.Plate.height d) ∧
      ∀ i : q.plate.Point, ∃ l : Launch c d, l.label ∈ N ∧
        l.x = c.w + q.atTile i • c.v ∧ l.y = 0 := by
  have near : Tendsto (fun t : ℚ => xy F (c.w + t • c.v) 0) (𝓝 0) (𝓝 (base c)) := by
    have cont : Continuous (fun t : ℚ => xy F (c.w + t • c.v) 0) := by
      apply continuous_pi
      rintro (_|i) <;> simp only [xy, duo_some, duo_none] <;> fun_prop
    simpa [base] using cont.tendsto 0
  obtain ⟨_, high, pos, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (near nb)
  obtain ⟨q, ok, tiny⟩ := Stride.tiny c.m d (lt_min c.pos pos.2)
  have span := (lt_min_iff.mp tiny).1
  refine ⟨q, span, ok, fun i => ?_⟩
  obtain ⟨mesh, nn, lo⟩ := q.loc i
  have loc : xy F (c.w + q.atTile i • c.v) 0 ∈ N :=
    sub ⟨pos.1.trans_le nn, lo.trans (lt_min_iff.mp tiny).2⟩
  exact ⟨⟨_, _, clears_direct c s ha nn, .inl
     ⟨rfl, _, mesh, ⟨nn, lo.trans span⟩, rfl⟩⟩, loc, rfl, rfl⟩

end

/-! ## A finite list sufficient for the launches
-/

section
open MvPolynomial

def Sampling : Prop :=
  ∀ {ι : Type} [Finite ι] (P : Set (ι → ℚ)),
    (interior (closure (qr '' P))).Nonempty → ∀ d : ℕ,
    ∃ s : Finset (ι → ℚ), (s : Set _) ⊆ P ∧
      ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ d → (∀ x ∈ s, eval (qr x) p = 0) → p = 0

variable {F : Face} {p : Bay F} {a : ℚ} {c : Course p a} {d : ℕ}

/-- For interpolation and coverage of the glint. -/
structure Enough (star : Stride c.m d) (s : Finset (Launch c d)) : Prop where
  interp (p : MvPolynomial (Option F) ℝ) :
    p.totalDegree ≤ d → (∀ i : s, eval (qr i.val.label) p = 0) → p = 0
  covers (i : star.plate.Point) :
    ∃ l : s, l.val.x = c.w + star.atTile i • c.v ∧ l.val.y = 0

theorem collect [Pair.GridAPI] (sample : Sampling)
    (c : Course p a) (sound : p.Sound) (ha : 0 < a) (d : ℕ)
    {N} (nb : N ∈ 𝓝 (base c)) :
    ∃ star : Stride c.m d,
      star.span < c.ε ∧ star.plate.Ready (Pair.Plate.height d) ∧
        ∃ s : Finset (Launch c d), Enough star s ∧ ∀ l : s, l.val.label ∈ N := by
  obtain ⟨star, tiny, ready, direct⟩ := straight c sound ha d nb
  choose f near go using direct
  obtain ⟨S, sub, test⟩ := sample _ (patch c sound ha d nb) d
  choose g eq using fun i : S => (sub i.property).2
  have fin := (Set.finite_range f).union (Set.finite_range g)
  refine ⟨star, tiny, ready, fin.toFinset, ⟨?_, ?_⟩, ?_⟩
  · intro p low zero
    apply test p low
    intro x hx
    have := zero ⟨_, fin.mem_toFinset.mpr (.inr ⟨⟨x, hx⟩, rfl⟩)⟩
    simpa [eq] using this
  · intro i
    exact ⟨⟨_, fin.mem_toFinset.mpr (.inl ⟨i, rfl⟩)⟩, go i⟩
  · rintro ⟨l, m⟩
    change l.label ∈ N
    rcases fin.mem_toFinset.mp m with ⟨i, rfl⟩|⟨i, rfl⟩
    · exact near i
    · rw [eq]
      exact (sub i.property).1

end

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic
