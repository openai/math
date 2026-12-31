module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourPass
import OAI.NumberTheory.Langlands.Fr.RibbonMelt

/-!
# Chords

Given matched prefixes and a small remaining tail, annotate to permit
an affine extension of the alignment motion on all fast bells.

-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Fr Real

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Bell

/-- Weight to convert a transition pole (either way) into a spacing cap. -/
def factor (ι : Type) [Fintype ι] : ℝ := 8 * Fintype.card ι + 8

/-- Matched across a step of normalized length `t` (`l` the scale for slow steps). -/
structure Link (l t : ℝ) (x y : Bell p ι) : Prop where
  fast_eq : y.fast = x.fast
  center_eq : y.center = x.center
  cap_eq : y.cap = x.cap
  near : ∃ a ≥ 0,
    (x.fast → factor ι * a ≤ t * x.cap) ∧
    (x.fast = false → factor ι * a ≤ x.cap ∧ factor ι * a ≤ t * l) ∧
    ∀ b, Sensor.Near a (x.ear b) (y.ear b)

def Small (x : Bell p ι) (l t : ℝ) :=
  x.fast = false ∧ x.center + x.cap ≤ t * l

/-- Annotated bells (used on the matched prefix). -/
structure Signal (x : Bell p ι) (l t : ℝ) : Prop where
  uncut : x.cut = false
  fast : x.fast → ∀ b z, |x.f b z - z| ≤ t * (x.cap / 4)
  slow : x.fast = false → ∀ b z, |x.f b z - z| ≤ x.cap / 4 ∧ |x.f b z - z| ≤ t * l

def Marked (x : Bell p ι) (l t : ℝ) :=
  x.Signal l t ∨ x.cut ∧ x.Small l t

structure Joint (l t : ℝ) (x y : Bell p ι) : Prop where
  left : x.Signal l t
  right : y.Signal l t
  center_eq : y.center = x.center
  cap_eq : y.cap = x.cap
  f_eq : y.f = x.f
  lower_eq (b) : deck (x.ear b).cell.lower = deck (y.ear b).cell.lower
  aligned (b) : Sensor.Aligned (x.ear b) (y.ear b) (x.f b)

lemma Link.mark {x y : Bell p ι} {l t} (h : Link l t x y) :
    ∃ x' y', x'.wipe = x.wipe ∧ y'.wipe = y.wipe ∧ Joint l t x' y' := by
  obtain ⟨a, ha, bf, bs, n⟩ := h.near
  choose f hf g using fun b => (n b).align ha
  have fast : x.fast → ∀ b z, |f b z - z| ≤ t * (x.cap / 4) := by
    intro e b z
    unfold factor at bf
    linarith only [bf e, hf b z, ha]
  have slow : x.fast = false → ∀ b z, |f b z - z| ≤ x.cap / 4 ∧ |f b z - z| ≤ t * l := by
    intro e b z
    unfold factor at bs
    constructor <;> linarith only [bs e, hf b z, ha, abs_nonneg (f b z - z)]
  refine ⟨x.mark false f, y.mark false f, rfl, rfl,
    ⟨rfl, fast, slow⟩, ⟨rfl, ?_, ?_⟩, h.center_eq, h.cap_eq, rfl, fun b => (n b).lower, g⟩
  · simpa only [Bell.mark, h.fast_eq, h.cap_eq]
  · simpa only [Bell.mark, h.fast_eq, h.cap_eq]

lemma mark_list {L R : List (Bell p ι)} {l t}
    (h : List.Forall₂ (Link l t) L R) :
    ∃ L' R' : List (Bell p ι), L'.map wipe = L.map wipe ∧
      R'.map wipe = R.map wipe ∧ List.Forall₂ (Joint l t) L' R' := by
  induction h with
  | nil => exact ⟨[], [], rfl, rfl, .nil⟩
  | cons h _ ih =>
    obtain ⟨L, R, hL, hR, hj⟩ := ih
    obtain ⟨x, y, hx, hy, hxy⟩ := h.mark
    exact ⟨x::L, y::R, by simp [hx, hL], by simp [hy, hR], .cons hxy hj⟩

end Bell

namespace Pass

def Link (l t : ℝ) (r s : Pass p ι) :=
  ∃ v w, s.bells = v ++ w ∧
    List.Forall₂ (Bell.Link l t) r.bells v ∧ ∀ y ∈ w, y.Small l t

def Joint (l t : ℝ) (r s : Pass p ι) :=
  ∃ v w, s.bells = v ++ w ∧
    List.Forall₂ (Bell.Joint l t) r.bells v ∧ ∀ y ∈ w, y.cut ∧ y.Small l t

structure Marked (r : Pass p ι) (l t : ℝ) : Prop where
  suffix : r.bells.Pairwise fun x y => x.cut → y.cut
  mark : ∀ x ∈ r.bells, x.Marked l t

variable {r s : Pass p ι} {l t : ℝ}

lemma Link.mark (h : Link l t r s) :
    ∃ r' s' : Pass p ι, r'.wipe = r.wipe ∧ s'.wipe = s.wipe ∧ Joint l t r' s' := by
  obtain ⟨v, w, e, g, c⟩ := h
  obtain ⟨R, V, hR, hV, j⟩ := Bell.mark_list g
  let f := fun y : Bell p ι => y.mark true y.f
  have hw : (w.map f).map Bell.wipe = w.map Bell.wipe := by rw [List.map_map]; rfl
  refine ⟨{r with bells := R}, {s with bells := V ++ w.map f}, ?_, ?_, V, w.map f, rfl, j, ?_⟩
  · simp [wipe, hR]
  · simp only [wipe, List.map_append, e, hV, hw]
  · rw [List.forall_mem_map]
    exact fun y hy => ⟨rfl, c y hy⟩

lemma coverL {α β : Type} {R : α → β → Prop} {u v} (h : List.Forall₂ R u v)
    {x} (hx : x ∈ u) : ∃ y ∈ v, R x y := by
  induction h with
  | nil => simp at hx
  | cons h _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, g⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, g⟩

lemma coverR {α β : Type} {R : α → β → Prop} {u v} (h : List.Forall₂ R u v)
    {y} (hy : y ∈ v) : ∃ x ∈ u, R x y :=
  coverL (R := flip R) (List.Forall₂.flip h) hy

private lemma pair_mem {α : Type} {R : α → α → Prop} {v : List α}
    (h : ∀ x ∈ v, ∀ y ∈ v, R x y) : v.Pairwise R :=
  (List.pairwise_of_forall (l := v) (R := fun _ _ => True) (by simp)).imp_of_mem
    fun hx hy _ => h _ hx _ hy

lemma Joint.left (h : Joint l t r s) : r.Marked l t := by
  obtain ⟨_, _, _, g, _⟩ := h
  have hs x (hx : x ∈ r.bells) : x.Signal l t := by
    obtain ⟨_, _, a⟩ := coverL g hx
    exact a.left
  exact ⟨pair_mem fun x hx _ _ => by simp [(hs x hx).uncut], fun x hx => .inl (hs x hx)⟩

lemma Joint.right (h : Joint l t r s) : s.Marked l t := by
  obtain ⟨v, w, e, g, c⟩ := h
  have hs y (hy : y ∈ v) : y.Signal l t := by
    obtain ⟨_, _, a⟩ := coverR g hy
    exact a.right
  constructor
  · rw [e, List.pairwise_append]
    exact ⟨pair_mem fun x hx _ _ => by simp [(hs x hx).uncut],
           pair_mem fun _ _ y hy _ => (c y hy).1, fun _ _ y hy _ => (c y hy).1⟩
  · rw [e, List.forall_mem_append]
    exact ⟨fun y hy => .inl (hs y hy), fun y hy => .inr (c y hy)⟩

def meet : Pitch p ι := fun a i =>
  if a.2.cut then 0 else a.2.bias a.1 + a.2.f a.1 ((a.2.ear a.1).q i)

def start : Pitch p ι := fun a i =>
  if a.2.fast then live a i else meet a i

def speed (t : ℝ) : Pitch p ι := fun a i => (meet a i - start a i) / t

def chord (t s : ℝ) : Pitch p ι := start + s • speed t

lemma chord_zero (t : ℝ) : chord (p := p) (ι := ι) t 0 = start := by simp [chord]

variable {x : Bell p ι}

lemma fast_bound (hm : x.Marked l t) (f : x.fast) (b i) :
    |meet (b, x) i - live (b, x) i| ≤ t * (x.cap / 4) := by
  rcases hm with u | u
  · simpa [meet, u.uncut, live] using u.fast f b ((x.ear b).q i)
  · simp [u.2.1] at f

lemma hit (hm : x.Marked l t) (b i) : chord t t (b, x) i = meet (b, x) i := by
  change start (b, x) i + t * ((meet (b, x) i - start (b, x) i) / t) = _
  by_cases h : t = 0
  · subst t
    cases f : x.fast
    · simp [start, f]
    · have g := fast_bound hm f b i
      simp at g
      simp [start, f, sub_eq_zero.mp g]
  · rw [mul_div_cancel₀ _ h]
    ring

lemma slow_chord (f : x.fast = false) (t s b i) :
    chord t s (b, x) i = meet (b, x) i := by simp [chord, speed, start, f]

variable {h : ℝ}

lemma jump (hm : x.Marked l t) (ha : x.Air h l) (hn : 0 ≤ t * l) (b i) :
    |live (b, x) i - start (b, x) i| ≤ t * l := by
  rw [abs_sub_comm]
  cases f : x.fast
  · rcases hm with g | ⟨c, _, u⟩
    · simpa [live, start, f, meet, g.uncut] using (g.slow f b ((x.ear b).q i)).2
    · simp [live, start, f, meet, c]
      apply (abs_add_le _ _).trans
      have hq := (ha.q b i).trans (half_le_self ha.cap)
      have hc : |x.bias b| = x.center := by
        cases b <;> simp [Bell.bias, abs_of_nonneg (ha.cap.trans ha.lower)]
      rw [abs_neg, abs_neg, hc, add_comm]
      exact (add_le_add_right hq _).trans u
  · simpa [start, f]

lemma band (hg : x.Signal l t) (ha : x.Air h l) (ht : 0 ≤ t) {s} (hs : s ∈ Set.Icc (-1:ℝ) 2)
    (b i) : |chord t s (b, x) i - x.bias b| ≤ x.cap := by
  have lv : |live (b, x) i - x.bias b| ≤ x.cap / 2 := by simpa [live] using ha.q b i
  suffices H : |chord t s (b, x) i - live (b, x) i| ≤ x.cap / 2 from
    (abs_sub_le _ _ _).trans ((add_le_add H lv).trans (by rw [add_halves]))
  cases f : x.fast
  · rw [slow_chord f]
    simpa [meet, hg.uncut, live] using
      (hg.slow f b ((x.ear b).q i)).1.trans (by linarith only [ha.cap])
  · have g := fast_bound (l := l) (Or.inl hg) f b i
    change |start (b, x) i + s * ((meet (b, x) i - start (b, x) i) / t) - _| ≤ _
    rw [show start (b, x) i = _ from ite_eq_left f, add_sub_cancel_left, abs_mul, abs_div, abs_of_nonneg ht]
    rcases ht.eq_or_lt with e | e
    · simpa [← e] using (show 0 ≤ x.cap / 2 by linarith only [ha.cap])
    · have h₁ : |s| ≤ 2 := abs_le.mpr ⟨le_trans (by norm_num) hs.1, hs.2⟩
      have h₂ := (div_le_iff₀ e).mpr (g.trans (mul_comm _ _).le)
      exact (mul_le_mul h₁ h₂ (by positivity) (by norm_num)).trans (by linarith)

lemma Marked.chord {k} (hm : r.Marked l t) (hv : r.Valid k h l) (ht : 0 ≤ t)
    {s} (hs : s ∈ Set.Icc (-1:ℝ) 2) : r.Plays Bell.cut (chord t s) where
  suffix := hm.suffix
  cut x hx c := by
    rcases hm.mark x hx with g | g
    · simp [g.uncut] at c
    · exact ⟨g.2.1, fun b i => (slow_chord g.2.1 t s b i).trans (ite_eq_left c)⟩
  band x hx c := by
    rcases hm.mark x hx with g | g
    · exact band g (hv.air x hx) ht hs
    · simp [g.1] at c

end Pass

namespace Pass

variable {r s : Pass p ι} {k : ℕ} {h l t : ℝ}

private lemma suffix_fit {u v : List (Bell p ι)} (j : List.Forall₂ (Bell.Joint l t) u v)
    {U L M w}
    (j₁ : Ribbon.Joins (side false) u U L)
    (j₂ : Ribbon.Joins (side false) (v ++ w) U M) :
    Ribbon.Joins (side false) w L M := by
  induction j generalizing U with
  | nil =>
    rw [Ribbon.Joins] at j₁
    rwa [← j₁]
  | @cons x y _ _ a _ ih =>
    rw [Ribbon.Joins] at j₁
    rw [List.cons_append, Ribbon.Joins] at j₂
    apply ih j₁.2.2
    rw [show deck (side false x).lower = _ from a.lower_eq false]
    exact j₂.2.2

local notation "Mod" => Submodule (AinfC p) (ι → FrameC p)

def Test (D : ℝ) (m : Bell p ι → Bool) (d : Pitch p ι) (M : Mod) (x : Bell p ι) :=
  ∀ b, lag (edge D m (b, x)) (deck (cell (b, x)).lower) ≤ M →
    (cell (b, x)).paint (weight D d (b, x)) ≤ M

lemma Plays.test (hv : r.Valid k h l) {m d} (hp : r.Plays m d)
    {D} (hd : h + h ≤ D) {M : Mod} :
    r.mix D d ≤ M ↔ deep p ι D ≤ M ∧ deck r.last ≤ M ∧
      ∀ x ∈ r.bells, Test D m d M x := by
  constructor
  · intro H
    obtain ⟨a, b, c⟩ := mix_le.mp H
    exact ⟨a, b, fun x hx b _ => c x hx b⟩
  · rintro ⟨a, b, c⟩
    refine sup_le (melt_le hv.ribbon_fit (hp.trails hv hd) b ?_) a
    rintro ⟨b, x⟩ hx
    exact c x ((mem_rib r).mp hx) b

private lemma note {x : Bell p ι} (hg : x.Signal l t) (D b) :
    weight D (chord t t) (b, x) =
      fun i => (offset D b + x.bias b) + x.f b ((x.ear b).q i) := by
  funext i
  simp [weight, hit (l := l) (Or.inl hg), meet, hg.uncut, add_assoc]

private lemma test_iff (hv : r.Valid k h l)
    (hp : r.Plays Bell.cut (chord t t)) (hp' : s.Plays Bell.cut (chord t t))
    {D} (hd : h + h ≤ D) {x y} (hx : x ∈ r.bells) (hy : y ∈ s.bells)
    (j : Bell.Joint l t x y) {M : Mod} :
    Test D Bell.cut (chord t t) M x ↔ Test D Bell.cut (chord t t) M y := by
  refine forall_congr' fun b => ?_
  have bias : y.bias b = x.bias b := by simp [Bell.bias, j.center_eq]
  have e : edge D Bell.cut (b, y) = edge D Bell.cut (b, x) := by
    simp [edge, low, j.left.uncut, j.right.uncut, bias, j.cap_eq]
  have xx := note j.left D b
  have yy := note j.right D b
  rw [bias, j.f_eq] at yy
  have ax i : edge D Bell.cut (b, x) ≤ weight D (chord t t) (b, x) i :=
    add_le_add_right (hp.floor hx b i) _
  have ay i : edge D Bell.cut (b, x) ≤ weight D (chord t t) (b, y) i := by
    rw [← e]
    exact add_le_add_right (hp'.floor hy b i) _
  rw [xx] at ax
  rw [yy] at ay
  simp only [xx, yy, e, cell, ← j.lower_eq b]
  refine imp_congr_right fun hl => ?_
  have E := (j.aligned b).switch _ (hv.edge_nonneg hd hx Bell.cut b)
    (fun i _ => ax i) (fun i _ => ay i) hl
  rw [← sup_eq_right, E, sup_eq_right]

/-- Eliminate the suffix held at ties. -/
private lemma suffix_test {D} {d : Pitch p ι} {M : Mod} (hd : deep p ι D ≤ M)
    {w U L} (hw : Ribbon.Joins (side false) w U L)
    (hc : ∀ y ∈ w, y.cut ∧ ∀ b i, d (b, y) i = 0) :
    (L ≤ M ∧ ∀ y ∈ w, Test D Bell.cut d M y) ↔ U ≤ M := by
  induction w generalizing U with
  | nil =>
    rw [Ribbon.Joins] at hw
    simp [hw]
  | cons y w ih =>
    rw [List.forall_mem_cons] at hc
    obtain ⟨⟨cut, q⟩, hc⟩ := hc
    rw [Ribbon.Joins] at hw
    obtain ⟨rfl, gf, gw⟩ := hw
    rw [List.forall_mem_cons, and_left_comm, ih gw hc]
    constructor
    · rintro ⟨test, lower⟩
      have paint := test false
      rw [show edge D Bell.cut (false, y) = 0 by simp [edge, offset, low, cut], lag_zero] at paint
      have e : ∀ i ∈ (cell (false, y)).pick, weight D d (false, y) i ≤ 0 := by
        simp [weight, offset, q]
      have a := Cell.lag_frame_le e
      rw [lag_zero, lag_zero] at a
      exact a.trans (sup_le (paint lower) lower)
    · intro h
      refine ⟨fun b _ => ?_, gf.lower_le.trans h⟩
      cases b
      · exact Cell.paint_le_deck.trans h
      · apply Cell.paint_le.mpr
        intro i _
        rw [show weight D d (true, y) i = D by simp [weight, offset, q]]
        exact lag_le_deep.trans hd

/-- The two chords meet at their terminal parameter on all sufficiently long
durations, despite the extra suffix and different Smith bases. -/
lemma Joint.mix_eq (j : Joint l t r s)
    (hv : r.Valid k h l) (hv' : s.Valid k h l) (eq : r.mid = s.mid)
    (ht : t ∈ Set.Icc (0:ℝ) 1) {D} (hd : h + h ≤ D) :
    r.mix D (chord t t) = s.mix D (chord t t) := by
  have t' : t ∈ Set.Icc (-1:ℝ) 2 :=
    ⟨le_trans (by norm_num) ht.1, ht.2.trans (by norm_num)⟩
  have hp := j.left.chord hv ht.1 t'
  have hp' := j.right.chord hv' ht.1 t'
  obtain ⟨v, w, e, f, g⟩ := j
  have vsub y (hy : y ∈ v) : y ∈ s.bells := by simp [e, hy]
  have cw : ∀ y ∈ w, y.cut ∧ ∀ b i, chord t t (b, y) i = 0 := by
    intro y hy
    have c := (g y hy).1
    exact ⟨c, (hp'.cut y (by simp [e, hy]) c).2⟩
  have sw : Ribbon.Joins (side false) w (deck r.last) (deck s.last) := by
    refine suffix_fit f (((fit_iff r).mp hv.fit).2) ?_
    rw [eq, ←e]
    exact ((fit_iff s).mp hv'.fit).2
  apply eq_of_forall_ge_iff
  intro M
  rw [hp.test hv hd, hp'.test hv' hd, e, List.forall_mem_append]
  refine and_congr_right fun H => ?_
  rw [and_comm, and_left_comm, suffix_test H sw cw]
  apply and_congr_left'
  constructor
  · intro g y hy
    obtain ⟨x, hx, j⟩ := coverR f hy
    exact (test_iff hv hp hp' hd hx (vsub y hy) j).mp (g x hx)
  · intro g x hx
    obtain ⟨y, hy, j⟩ := coverL f hx
    exact (test_iff hv hp hp' hd hx (vsub y hy) j).mpr (g y hy)

end Pass

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
