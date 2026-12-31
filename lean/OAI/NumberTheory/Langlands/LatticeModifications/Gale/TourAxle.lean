module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourPlan
public import OAI.NumberTheory.Langlands.LatticeModifications.Shelf

/-!
# One-step interface for traversing ribbons

Positions at a moment are lattices on several lanes. Two preceding frame
factors (one per side) ground these, via a fixed shelf, in the ambient
module. This captures the twisting by tags during travel: even when only
one lane moves by an edge, we can put a right scalar diagonal factor
into the preceding frame, for the required correction. These preceding
frames are to be kept constant across a family.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Fr Matrix _root_.OAI.NumberTheory.Langlands.Witt
variable {p : Nat.Primes} {n : ℕ} {E L ι : Type} [Fintype ι] [DecidableEq ι]
  {s : Shelf ι n E L} {X : Sheet p}

abbrev Places (p : Nat.Primes) (n : ℕ) (E L : Type) :=
  L → Lat p n E

def representative (x : Lat p n E) : Plinth p n E :=
  (Coset.mk_surjective x).choose

lemma mk_representative (x : Lat p n E) : Coset.mk _ (representative x) = x :=
  (Coset.mk_surjective x).choose_spec

def aloft (s : Shelf ι n E L) (f : Fr p ι) (v : Places p n E L) :=
  f * s.fill (representative ∘ v)

lemma aloft_deck (s : Shelf ι n E L) (f : Fr p ι)
    {v : Places p n E L} {g : L → Plinth p n E}
    (h : ∀ i, Coset.mk _ (g i) = v i) :
    deck (aloft s f v) = deck (f * s.fill g) := by
  choose u hu using fun i => Coset.mk_eq_mk.mp
    ((h i).trans (mk_representative _).symm)

  have e : representative ∘ v =
      g * fun i => Gauge.map (algebraMap (AinfC p) (FrameC p)) (u i) :=
    (funext hu).symm
  rw [aloft, e, map_mul, ← Shelf.map_fill, ← mul_assoc]
  exact Lens.deck_mul ..

namespace Hop

variable (x : Hop p n E L) (v : Places p n E L)

def Ready := v x.lane = x.post.src

open Classical in
def after : Places p n E L :=
  Function.update v x.lane x.post.dst

open Classical in
def row (i : L) (l : List (Hop p n E L)) :=
  l.filterMap fun x => if i = x.lane then some x.post else none

def Route (v : Places p n E L) (l : List (Hop p n E L)) (w : Places p n E L) :=
  ∀ i, Post.Trail (v i) (row i l) (w i)

lemma route_nil (w) : Route v [] w ↔ v = w :=
  forall_congr' (fun _ => by simp [row, Post.Trail]) |>.trans funext_iff.symm

lemma route_cons (w l) :
    Route v (x::l) w ↔ x.Ready v ∧ Route (x.after v) l w := by
  classical
  constructor
  · intro h
    have a := h x.lane
    simp [row, Post.Trail] at a
    refine ⟨a.1, fun i => ?_⟩
    by_cases hi : i = x.lane
    · subst i; simpa [after, row] using a.2
    · simpa [after, row, hi] using h i
  · rintro ⟨r, h⟩ i
    by_cases hi : i = x.lane
    · subst i
      unfold Ready at r
      simpa [after, row, Post.Trail, r] using h x.lane
    · simpa [after, row, hi] using h i

end Hop

structure Axle (p : Nat.Primes) (n : ℕ) (E L ι : Type) [Fintype ι] [DecidableEq ι] where
  pos : Places p n E L
  back : Bool → Fr p ι

namespace Axle
variable (a : Axle p n E L ι)

def frame (s : Shelf ι n E L) (b : Bool) := aloft s (a.back b) a.pos

def Stet {D : Type} (a : D → Axle p n E L ι) := ∀ z w, (a z).back = (a w).back

end Axle

def Sensor.Thread {q : ℕ} [Fact q.Prime] (g : Sensor q ι) (u v : Fr q ι) :=
  deck u = deck g.cell.frame ∧ deck g.cell.lower = deck v

/-- Required readings from lifted analytic columns. -/
structure Hums (X : Sheet p) (cost : ℝ) (g : X.Pt → Sensor p ι) : Prop where
  pick (z w) : (g z).cell.pick = (g w).cell.pick
  reads : ∃ c ∈ Set.Icc 0 (2 * cost), ∃ v : ι → X.Pt → ι → FrameC p,
    (∀ i, X.Ray (v i)) ∧ ∀ z, (g z).Reads c (fun i => v i z)

structure Rotor (p : Nat.Primes) (n : ℕ) (E L ι : Type) [Fintype ι] [DecidableEq ι] where
  turn : L → Step n E → StringTag p → Bool → Fr p ι
  ear : Axle p n E L ι → Hop p n E L → Bool → Sensor p ι
  load : Step n E → ℝ

namespace Rotor
variable (R : Rotor p n E L ι)

def next (a : Axle p n E L ι) (x : Hop p n E L) : Axle p n E L ι where
  pos := x.after a.pos
  back b := a.back b * R.turn x.lane x.post.step x.post.tag b

structure Tone (s : Shelf ι n E L) (c : ℝ) (a : Axle p n E L ι) (x : Hop p n E L) : Prop where
  fee (b) : (R.ear a x b).Fee c
  hot : (R.ear a x true).Thread ((R.next a x).frame s true) (a.frame s true)
  cold : (R.ear a x false).Thread (a.frame s false) ((R.next a x).frame s false)
  head : (R.ear a x true).price = x.volt
  tail : (R.ear a x false).price = -x.volt
  card : (R.ear a x true).cell.pick.card = R.load x.post.step

structure Sound (s : Shelf ι n E L) : Prop where
  tone {c a x} : x.post.Good c → x.Ready a.pos → R.Tone s c a x
  near {c a x y} : x.post.Good c → x.Ready a.pos → y.post.Good c →
    x.lane = y.lane → ∀ {r}, Post.Link r x.post y.post →
    ∀ b, Sensor.Near r (R.ear a x b) (R.ear a y b)
  hum {X : Sheet p} {c a x} : 0 ≤ c →
    Hop.Lit X x → Axle.Stet a →
    (∀ z, (x z).post.Good c) → (∀ z, (x z).Ready (a z).pos) →
    ∀ b, Hums X c (fun z => R.ear (a z) (x z) b)

def bell (a : Axle p n E L ι) (x : Note p n E L) : Bell p ι where
  ear := R.ear a x.hop
  center := x.center
  cap := x.cap (Bell.factor ι)
  fast := x.fast

local notation "Q" => Bell.factor ι
variable {R} {a : Axle p n E L ι} {x y : Note p n E L} {h l t : ℝ}

lemma factor (ι : Type) [Fintype ι] : 2 ≤ Bell.factor ι := by
  unfold Bell.factor; linarith

lemma air (hx : x.Air Q h l) (g : R.Tone s x.budget a x.hop) :
    (R.bell a x).Air h l where
  cap := mul_nonneg (by linarith [factor ι]) hx.good.budget
  lower := sub_nonneg.mp hx.lower
  upper := hx.upper
  slow := hx.slow
  q b i := ((g.fee b).q_le hx.good.budget i).trans (by
    change _ ≤ (Q * x.budget) / 2
    linarith [mul_le_mul_of_nonneg_right (factor ι) hx.good.budget])

lemma score (g : R.Tone s x.budget a x.hop) : (R.bell a x).score = x.score := by
  simp [Bell.score, bell, g.head, Note.score]

lemma base (g : R.Tone s x.budget a x.hop) :
    (R.bell a x).base = x.base R.load := by
  simp [Bell.base, bell, Bell.bare, Bell.bias, g.card, Note.base]

lemma plain (g : R.Tone s x.budget a x.hop) (hb : x.Bare) :
    (R.bell a x).fast ∧ ((R.bell a x).ear true).price = 0 :=
  ⟨hb.1, g.head.trans hb.2⟩

lemma Sound.link (hr : R.Sound s) (j : Note.Link Q l t x y)
    (hx : x.Good) (hy : y.Good) (he : x.hop.Ready a.pos) :
    Bell.Link l t (R.bell a x) (R.bell a y) ∧ R.next a x.hop = R.next a y.hop := by
  obtain ⟨c, hc, hf, hs, h⟩ := j.near
  refine ⟨⟨j.fast.symm, j.center.symm, by simp [bell, Note.cap, j.budget],
    c, hc, hf, hs, hr.near hx.post he (j.budget.symm ▸ hy.post) j.lane h⟩, ?_⟩
  simp [next, Hop.after, j.lane, h.dst, h.step, h.tag]

lemma Sound.ring (hr : R.Sound s)
    {x : X.Pt → Note p n E L} {a : X.Pt → Axle p n E L ι}
    (g : Note.Lit X x) (ha : Axle.Stet a) (hx : ∀ z, (x z).Good)
    (he : ∀ z, (x z).hop.Ready (a z).pos) :
    Bell.Ringing X (fun z => R.bell (a z) (x z)) ∧
    Axle.Stet fun z => R.next (a z) (x z).hop := by
  obtain ⟨c, hc, h⟩ : ∃ c ≥ 0, ∀ z, (x z).budget = c := by
    rcases isEmpty_or_nonempty X.Pt with e | ⟨⟨w⟩⟩
    · exact ⟨0, le_rfl, isEmptyElim⟩
    · exact ⟨_, (hx w).budget, fun z => g.budget z w⟩
  have u := hr.hum hc g.hop ha (fun z => h z ▸ (hx z).post) he
  refine ⟨⟨g.center, fun z w b => (u b).pick z w, ?_, ?_⟩, ?_⟩
  · intro z
    have e := hr.tone (hx z).post (he z)
    simp [bell, e.head, e.tail]
  · intro b
    obtain ⟨d, hd, v, hv, t⟩ := (u b).reads
    exact ⟨d, v, hv, hd.1, fun z => ⟨hd.2.trans
      (by simpa [bell, Note.cap, h] using mul_le_mul_of_nonneg_right (factor ι) hc), t z⟩⟩
  · intro z w
    simp [next, g.hop.lane z w, g.hop.post.step z w, g.hop.post.tag z w, ha z w]

end Rotor

namespace Sheet

lemma Bright.mul {x y : X.Pt → Fr p ι} (hx : X.Bright x) (hy : X.Bright y) :
    X.Bright fun z => x z * y z := by
  constructor
  · intro i j
    simp only [Units.val_mul, Matrix.mul_apply, ← Finset.sum_fn]
    exact sum_mem fun k _ => X.lit.mul_mem (hx.entry i k) (hy.entry k j)
  · intro i j
    simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_apply, ← Finset.sum_fn]
    exact sum_mem fun k _ => X.lit.mul_mem (hy.inv i k) (hx.inv k j)

open GeneralLinearGroup

lemma bright_of_map (m : GL ι X.coeff) (x : X.Pt → Fr p ι)
    (h : ∀ z, map (X.eval z) m = map MF.of (x z)) :
    X.Bright x := by
  constructor
  · intro i j
    rw [mem_lit, mem_series]
    exact ⟨m.val i j, fun z => congrArg (fun a => a.val i j) (h z)⟩
  · intro i j
    rw [mem_lit, mem_series]
    have h' (z) : map (X.eval z) (m⁻¹) = map MF.of ((x z)⁻¹) := by
      rw [map_inv, map_inv, h]
    exact ⟨(m⁻¹).val i j, fun z => congrArg (fun a => a.val i j) (h' z)⟩

lemma bright_fill (s : Shelf ι n E L) (g : L → X.Pt → Plinth p n E)
    (h : ∀ i, X.Analytic (fun z => Gauge.map MF.of (g i z))) :
    X.Bright fun z => s.fill (fun i => g i z) := by
  choose m hm using h
  refine bright_of_map (s.fill m) _ (fun z => ?_)
  rw [Shelf.map_fill, Shelf.map_fill]
  exact congrArg _ (funext (fun i => hm i z))

end Sheet

lemma Axle.Stet.shine {a : X.Pt → Axle p n E L ι} (h : Stet a)
    (hv : ∀ i, Gleam X (fun z => (a z).pos i)) (s : Shelf ι n E L) (b) :
    Shine X fun z => (a z).frame s b := by
  choose g hg e using hv
  have hb : X.Bright (fun z => (a z).back b) := by
    obtain ⟨c, hc⟩ : ∃ c, ∀ z, (a z).back b = c := by
      rcases isEmpty_or_nonempty X.Pt with h' | ⟨⟨w⟩⟩
      · exact ⟨1, isEmptyElim⟩
      · exact ⟨_, fun z => congrFun (h z w) b⟩
    rw [funext hc]; exact Sheet.bright_const _
  exact ⟨_, hb.mul (Sheet.bright_fill s g hg), fun z => aloft_deck _ _ (fun i => e i z)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
