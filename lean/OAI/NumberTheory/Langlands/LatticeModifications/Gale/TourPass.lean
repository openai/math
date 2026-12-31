module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourSensor
public import OAI.NumberTheory.Langlands.Fr.Clasp
import OAI.NumberTheory.Langlands.Fr.RibbonMelt

/-!
# Single passes

An outward pass defines both halves of a ribbon: hot in reverse, cold direct.
The two steps corresponding to a bell have matched timing bands;
we will arrange that their prices cancel. `cut` and `f` are
auxiliary annotations, not used till interpolating.

-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Fr Real

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

structure Bell (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] where
  ear : Bool → Sensor p ι
  center : ℝ
  cap : ℝ
  fast : Bool
  cut : Bool := false
  f : Bool → ℝ → ℝ := fun _ => id

@[ext]
structure Pass (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] where
  first : Fr p ι
  mid : Fr p ι
  last : Fr p ι
  bells : List (Bell p ι)

namespace Bell

variable (x : Bell p ι)

def bias (b : Bool) := if b then -x.center else x.center

structure Air (h l : ℝ) : Prop where
  cap : 0 ≤ x.cap
  lower : x.cap ≤ x.center
  upper : x.center + x.cap ≤ h
  slow : x.fast = false → x.center + x.cap ≤ l
  q (b i) : |(x.ear b).q i| ≤ x.cap / 2

def split (y : Bell p ι) := y.center + y.cap ≤ x.center - x.cap

end Bell

namespace Pass

abbrev Tag (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Bool × Bell p ι

abbrev Pitch (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Tag p ι → ι → ℝ

def cell (a : Tag p ι) := (a.2.ear a.1).cell

variable (r : Pass p ι)

def clasp : Clasp p ι (Tag p ι) :=
  ⟨r.first, r.mid, r.last, r.bells.reverse.map (true, ·), r.bells.map (false, ·)⟩

@[simp] lemma mem_hot {b x} : (b, x) ∈ r.clasp.hot ↔ b = true ∧ x ∈ r.bells := by
  cases b <;> simp [clasp]

@[simp] lemma mem_cold {b x} : (b, x) ∈ r.clasp.cold ↔ b = false ∧ x ∈ r.bells := by
  cases b <;> simp [clasp]

@[mk_iff] structure Valid (k : ℕ) (h l : ℝ) : Prop where
  count : r.bells.length + r.bells.length ≤ k
  fit : r.clasp.Fit cell
  air : ∀ x ∈ r.bells, x.Air h l
  apart : r.bells.Pairwise Bell.split

def rib : Ribbon p ι (Tag p ι) :=
  ⟨r.first, r.last, r.clasp.hot ++ r.clasp.cold⟩

@[simp] lemma mem_rib {b x} : (b, x) ∈ r.rib.steps ↔ x ∈ r.bells := by
  cases b <;> simp [rib]

variable {r} {k : ℕ} {h l : ℝ}

lemma Valid.ribbon_fit (hv : r.Valid k h l) : r.rib.Fit cell :=
  hv.fit.head.append hv.fit.tail rfl

/-- Literal offsets, without annotations. -/
def live : Pitch p ι :=
  fun a i => a.2.bias a.1 + (a.2.ear a.1).q i

structure Plays (r : Pass p ι) (m : Bell p ι → Bool) (d : Pitch p ι) : Prop where
  suffix : r.bells.Pairwise fun x y => m x → m y
  cut : ∀ x ∈ r.bells, m x → x.fast = false ∧ ∀ b i, d (b, x) i = 0
  band : ∀ x ∈ r.bells, m x = false → ∀ b i, |d (b, x) i - x.bias b| ≤ x.cap

lemma Valid.live (hv : r.Valid k h l) : r.Plays (fun _ => false) live where
  suffix := hv.apart.imp fun _ => id
  cut := by simp
  band := by
    intro x hx _ b i
    simpa [Pass.live] using
      (hv.air x hx).q b i |>.trans (half_le_self (hv.air x hx).cap)

/-- Lower bound on pitch used to absorb lag in all later steps. -/
def low (m : Bell p ι → Bool) (a : Tag p ι) :=
  if m a.2 then 0 else a.2.bias a.1 - a.2.cap

namespace Plays

variable {m : Bell p ι → Bool} {d : Pitch p ι} (hp : r.Plays m d)
include hp

lemma floor {x} (hx : x ∈ r.bells) (b i) :
    low m (b, x) ≤ d (b, x) i := by
  cases e : m x
  · simp only [low, e, Bool.false_eq_true, ↓reduceIte]
    linarith only [(abs_le.mp (hp.band x hx e b i)).1]
  · simp [low, e, (hp.cut x hx e).2]

omit hp in
lemma limits {x : Bell p ι} (ha : x.Air h l) (m) :
    -h ≤ low m (true, x) ∧ 0 ≤ low m (false, x) := by
  cases e : m x <;> simp [low, e, Bell.bias] <;> (try constructor) <;>
    linarith only [ha.upper, ha.cap, ha.lower]

variable (hv : r.Valid k h l)
include hv

lemma limits' {x} (hx : x ∈ r.bells) (i : ι) :
    d (true, x) i ≤ 0 ∧ d (false, x) i ≤ h := by
  have ha := hv.air x hx
  cases e : m x
  · have hi b := (abs_le.mp (hp.band x hx e b i)).2
    constructor
    · linarith only [show d (true, x) i - (-x.center) ≤ _ from hi true, ha.lower]
    · linarith only [show d (false, x) i - x.center ≤ _ from hi false, ha.upper]
  · simp only [(hp.cut x hx e).2, le_refl, true_and]
    linarith only [ha.upper, ha.cap, ha.lower]

lemma desc : r.bells.Pairwise fun x y =>
    (∀ i, d (false, y) i ≤ low m (false, x)) ∧ (∀ i, d (true, x) i ≤ low m (true, y)) := by
  refine (hv.apart.and hp.suffix).imp_of_mem ?_
  rintro x y hx hy ⟨s, u⟩
  unfold Bell.split at s
  cases e : m y
  · have f : m x = false := Bool.eq_false_iff.mpr fun hx => by simpa [e] using u hx
    simp [low, e, f, Bell.bias]
    constructor
    · intro i
      have H : d (false, y) i - y.center ≤ _ := (abs_le.mp (hp.band y hy e false i)).2
      linarith only [H, s]
    · intro i
      have H : d (true, x) i - (-x.center) ≤ _ := (abs_le.mp (hp.band x hx f true i)).2
      linarith only [H, s]
  · constructor
    · intro i
      rw [(hp.cut y hy e).2]
      exact (limits (hv.air x hx) m).2
    · intro i
      simpa [low, e] using (hp.limits' hv hx i).1

lemma sorted : r.clasp.Sorted cell h d where
  hot := by
    rintro ⟨b, x⟩ hmem i -
    obtain ⟨rfl, hx⟩ := (mem_hot r).mp hmem
    exact ⟨((limits (hv.air x hx) m).1.trans (hp.floor hx _ _)), (hp.limits' hv hx i).1⟩
  cold := by
    rintro ⟨b, x⟩ hmem i -
    obtain ⟨rfl, hx⟩ := (mem_cold r).mp hmem
    exact ⟨((limits (hv.air x hx) m).2.trans (hp.floor hx _ _)), (hp.limits' hv hx i).2⟩
  desc_hot := by
    simp only [clasp, Clasp.Desc, List.pairwise_map, List.pairwise_reverse]
    exact (hp.desc hv).imp_of_mem fun _ hy u i _ j _ =>
      (u.2 j).trans (hp.floor hy _ i)
  desc_cold := by
    simp only [clasp, Clasp.Desc, List.pairwise_map]
    exact (hp.desc hv).imp_of_mem fun hx _ u i _ j _ =>
      (u.1 j).trans (hp.floor hx _ i)

end Plays

def offset (D : ℝ) (b : Bool) := if b then D else 0

def weight (D : ℝ) (d : Pitch p ι) : Pitch p ι :=
  fun a i => offset D a.1 + d a i

def edge (D : ℝ) (m : Bell p ι → Bool) (a : Tag p ι) :=
  offset D a.1 + low m a

lemma Valid.edge_nonneg (hv : r.Valid k h l) {D} (hd : h + h ≤ D) {x} (hx : x ∈ r.bells)
    (m b) : 0 ≤ edge D m (b, x) := by
  have g := hv.air x hx
  obtain ⟨h₁, h₂⟩ := Plays.limits g m
  cases b
  · simpa [edge, offset]
  · simp only [edge, offset, ↓reduceIte]
    linarith only [hd, h₁, g.cap, g.lower, g.upper]

lemma Plays.trails {m d} (hp : r.Plays m d) (hv : r.Valid k h l) {D} (hd : h + h ≤ D) :
    r.rib.steps.Pairwise fun a b => ∀ i, weight D d b i ≤ edge D m a := by
  rw [rib]
  change List.Pairwise _ (r.clasp.hot ++ r.clasp.cold)
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · simp only [clasp, List.pairwise_map, List.pairwise_reverse]
    exact (hp.desc hv).imp fun u i => add_le_add_right (u.2 i) _
  · simp only [clasp, List.pairwise_map]
    exact (hp.desc hv).imp fun u i => add_le_add_right (u.1 i) _
  · rintro ⟨b, x⟩ hx' ⟨c, y⟩ hy' i
    obtain ⟨rfl, hx⟩ := (mem_hot r).mp hx'
    obtain ⟨rfl, hy⟩ := (mem_cold r).mp hy'
    have h₁ := (limits (hv.air x hx) m).1
    have h₂ := (hp.limits' hv hy i).2
    simpa [edge, weight, offset] using h₂.trans (show h ≤ D + low m (true, x) by linarith only [hd, h₁])

variable {α : Type} {b : Ribbon p ι α} {c : α → Cell p ι} {w : α → ι → ℝ} {e : α → ℝ}

lemma lag_melt (hf : b.Fit c) (ht : b.steps.Pairwise fun x y => ∀ i, w y i ≤ e x)
    {x} (hx : x ∈ b.steps) : lag (e x) (deck (c x).lower) ≤ b.melt c w := by
  obtain ⟨s, t, g⟩ := List.append_of_mem hx
  rw [g, List.pairwise_append, List.pairwise_cons] at ht
  exact hf.lag_lower_le g fun y hy i _ => ht.2.1.1 y hy i

/-- Melt inclusion by backwards absorption. -/
lemma melt_le (hf : b.Fit c) (ht : b.steps.Pairwise fun x y => ∀ i, w y i ≤ e x)
    {M : Submodule (AinfC p) (ι → FrameC p)}
    (hl : deck b.last ≤ M)
    (hp : ∀ x ∈ b.steps, lag (e x) (deck (c x).lower) ≤ M → (c x).paint (w x) ≤ M) :
    b.melt c w ≤ M := by
  revert ht hl hp
  refine hf.induction (motive := fun b =>
    (b.steps.Pairwise fun x y => ∀ i, w y i ≤ e x) → deck b.last ≤ M →
    (∀ x ∈ b.steps, lag (e x) (deck (c x).lower) ≤ M → (c x).paint (w x) ≤ M) →
    b.melt c w ≤ M) ?_ ?_
  · intro b g _ ht hl hp
    rwa [Ribbon.melt_nil g]
  · intro b s x g last _ first _ sf ih ht hl hp
    rw [Ribbon.melt_cons g last]
    rw [last] at hl
    rw [g] at hp
    rw [g, List.pairwise_cons] at ht
    have h := ih ht.2 hl fun y hy => hp y (List.mem_cons_of_mem x hy)
    refine sup_le (hp x (by simp) ?_) h
    rw [← first]
    exact (sf.lag_first_le fun y hy i _ => ht.1 y hy i).trans h

def mix (r : Pass p ι) (D : ℝ) (d : Pitch p ι) :=
  r.rib.melt cell (weight D d) ⊔ deep p ι D

lemma mix_le {M D d} :
    r.mix D d ≤ M ↔ deep p ι D ≤ M ∧ deck r.last ≤ M ∧
        ∀ x ∈ r.bells, ∀ b, (cell (b, x)).paint (weight D d (b, x)) ≤ M := by
  rw [mix, sup_le_iff, and_comm, Ribbon.melt_le]
  apply and_congr_right'
  apply and_congr_right'
  constructor
  · intro h x hx b
    exact h _ (by simpa)
  · rintro h ⟨b, x⟩ hx
    exact h x (by simpa using hx) b

lemma joins_map {β : Type} (f : β → α) (s : List β) (U L) :
    Ribbon.Joins c (s.map f) U L ↔ Ribbon.Joins (c ∘ f) s U L := by
  induction s generalizing U with
  | nil => rfl
  | cons a s ih =>
    rw [List.map_cons, Ribbon.Joins, Ribbon.Joins, ih]
    rfl

end Pass

namespace Bell

def mark (x : Bell p ι) (g : Bool) (f : Bool → ℝ → ℝ) : Bell p ι :=
  {x with cut := g, f := f}

def wipe (x : Bell p ι) := x.mark false (fun _ => id)

lemma wipe_air (x : Bell p ι) (h l) : x.wipe.Air h l ↔ x.Air h l :=
  ⟨fun a => ⟨a.cap, a.lower, a.upper, a.slow, a.q⟩, fun a => ⟨a.cap, a.lower, a.upper, a.slow, a.q⟩⟩

end Bell

namespace Pass

@[simps] def wipe (r : Pass p ι) := {r with bells := r.bells.map Bell.wipe}

variable (r : Pass p ι)

def side (b : Bool) (x : Bell p ι) := cell (b, x)

lemma fit_iff :
    r.clasp.Fit cell ↔
      Ribbon.Joins (side true) r.bells.reverse (deck r.first) (deck r.mid) ∧
      Ribbon.Joins (side false) r.bells (deck r.mid) (deck r.last) := by
  have : r.clasp.Fit cell ↔ r.clasp.head.Fit cell ∧ r.clasp.tail.Fit cell :=
    ⟨fun h => ⟨h.head, h.tail⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [this]
  simp only [clasp, Clasp.head, Clasp.tail, Ribbon.Fit, joins_map]
  rfl

lemma wipe_fit : r.wipe.clasp.Fit cell ↔ r.clasp.Fit cell := by
  rw [fit_iff, fit_iff, wipe_bells, ← List.map_reverse, joins_map, joins_map]
  rfl

lemma wipe_valid (k h l) : r.wipe.Valid k h l ↔ r.Valid k h l := by
  rw [valid_iff, valid_iff, wipe_fit]
  simp only [wipe_bells, List.length_map, List.forall_mem_map, Bell.wipe_air, List.pairwise_map]
  rfl

lemma wipe_mix (D) : r.wipe.mix D live = r.mix D live := by
  have g (M) : r.wipe.mix D live ≤ M ↔ r.mix D live ≤ M := by
    rw [mix_le, mix_le, wipe_bells, List.forall_mem_map]
    rfl
  exact le_antisymm ((g _).mpr le_rfl) ((g _).mp le_rfl)

lemma joined_steps :
    r.clasp.joined.steps = r.rib.steps.map (fun a => (a.1, a)) := by
  simp only [clasp, Clasp.joined, rib, List.map_append, List.map_map]
  rfl

open Period Matrix

lemma shell (r : ℝ → Pass p ι) (d : Pitch p ι) (g b : GL ι ℚ_[p]) (T : ℝ)
    {u} (hu : u ∈ Digit.slit p) :
    Clasp.shell (fun v => (r v).clasp) cell g b d T u =
      shape g b ((r u).mix (T * exp (-u)) d) := by
  rw [Clasp.shell, ite_eq_left hu, Ribbon.shell, mix]
  congr 2
  let m (a : Bool × Tag p ι) i := Clasp.temp d T u a i * exp (-u)
  have wm (a : Tag p ι) : m (a.1, a) = weight (T * exp (-u)) d a := by
    funext i
    simp only [m, Clasp.temp, weight, offset, add_mul]
    rw [mul_comm (exp u), mul_assoc, ← exp_add]
    cases a.1 <;> simp
  have h M : (r u).clasp.joined.melt (Clasp.cells cell) m ≤ M ↔
      (r u).rib.melt cell (weight (T * exp (-u)) d) ≤ M := by
    rw [Ribbon.melt_le, Ribbon.melt_le, joined_steps, List.forall_mem_map]
    simp only [wm]
    rfl
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

end Pass

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
