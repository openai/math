module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Arrows

/-!
# Macroscopic averaging, D7

An object-valued family indexed by all selections of samples
in a sequence of index sets S. Represent it by a sequence of families
with common temperature caps (`AverageRule.Good`). Take averages on these
families, e.g. W-center, obtaining an object (`AverageRule.ArithmeticOrbits`).
Liveness of the average, preservation of arrows and of order, and
uniqueness of the mean follow from the pointwise properties of the
averaging operator `AverageRule`.

Cf. legacy PeriodRelations/Knot/Seen, PeriodRelations/Halmos and PeriodRelations/LimitStates disk and
path constructions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates

open Filter Set
open scoped Alphabet unitInterval

variable [Digit] {ι : Type*} {B : Batch ι}

/-- Averaging recipe. -/
structure AverageRule (B : Batch ι) (S : ι → Type*) where
  inhabited' (i : ι) : Nonempty (S i)
  reg {i : ι} {X : Type} (x : S i → B.arena i X) : Prop
  apply {i : ι} {X : Type} (x : S i → B.arena i X) : B.arena i X
  reg_const {i : ι} {X : Type} (x : B.arena i X) : reg (fun _ => x)
  apply_const {i : ι} {X : Type} (x : B.arena i X) : apply (fun _ => x) = x
  reg_comp {i : ι} {X Y : Type}
    {x : S i → B.arena i X} (hx : reg x)
    {g : B.arena i X → B.arena i Y}
    (hg : ∀ x y, dist (g x) (g y) ≤ dist x y) : reg (g ∘ x)
  caps_apply {i : ι} {X : Type} [AddCommGroup X] {l u : ℝ}
    {x : S i → B.arena i X} (hx : reg x)
    (hc : ∀ s, Arena.Caps l u (x s)) : Arena.Caps l u (apply x)
  defect_apply {i : ι} {X Y : Type} [AddCommGroup Y]
    {x : S i → B.arena i X} {y : S i → B.arena i Y}
    (hx : reg x) (hy : reg y) (f : X → Y) :
    ∃ s, Arena.defect f (apply x) (apply y) ≤ Arena.defect f (x s) (y s)
  length_apply {i : ι} {X Y : Type}
    {x : S i → B.arena i X} {y : S i → B.arena i Y}
    (hx : reg x) (hy : reg y) :
    ∃ s, (B.arena i).length (apply x) - (B.arena i).length (apply y) ≤
      (B.arena i).length (x s) - (B.arena i).length (y s)

namespace AverageRule

variable {S : ι → Type*} (G : AverageRule B S) {X Y : ι → Type}

abbrev Family (B : Batch ι) (S : ι → Type*) (X : ι → Type) :=
  ∀ i, S i → B.arena i (X i)

def entry (x : Family B S X) (s : ∀ i, S i) : Raw B X := fun i => x i (s i)

def center (x : Family B S X) : Raw B X := fun i => G.apply (x i)

def Caps [∀ i, AddCommGroup (X i)] (l u : ℝ) (x : Family B S X) : Prop :=
  ∀ᶠ i in B.U, ∀ t, Arena.Caps l u (x i t)

def Reg (x : Family B S X) : Prop := ∀ᶠ i in B.U, G.reg (x i)

def pick (G : AverageRule B S) : ∀ i, S i := fun i => (G.inhabited' i).some

variable {G} {x : Family B S X} {y : Family B S Y}

private theorem select {p : ∀ i, S i → Prop} (G : AverageRule B S)
    (h : ∀ᶠ i in B.U, ∃ s, p i s) :
    ∃ s : ∀ i, S i, ∀ᶠ i in B.U, p i (s i) := by
  classical
  exact ⟨fun i => if h : ∃ t, p i t then h.choose else G.pick i,
    h.mono fun i hi => by simp only [dite_eq_left hi]; exact hi.choose_spec⟩

theorem defect_center [∀ i, AddCommGroup (Y i)]
    (hx : G.Reg x) (hy : G.Reg y) (f : ∀ i, X i → Y i) :
    ∃ s, Raw.defect f (G.center x) (G.center y) ≤ Raw.defect f (entry x s) (entry y s) := by
  have h := (hx.and hy).mono fun i h => G.defect_apply h.1 h.2 (f i)
  obtain ⟨s, hs⟩ := G.select h
  exact ⟨s, B.eval_mono hs⟩

theorem length_center (hx : G.Reg x) (hy : G.Reg y) :
    ∃ s, (G.center x).length - (G.center y).length ≤
      (entry x s).length - (entry y s).length := by
  have h := (hx.and hy).mono fun i h => G.length_apply h.1 h.2
  obtain ⟨s, hs⟩ := G.select h
  refine ⟨s, ?_⟩
  simp only [Raw.length, ← Scale.eval_sub]
  exact B.eval_mono hs

variable [∀ i, AddCommGroup (X i)]

theorem Caps.center {l u} (hc : Caps l u x) (hr : G.Reg x) :
    Raw.Caps l u (G.center x) :=
  (hr.and hc).mono fun _ h => G.caps_apply h.1 h.2

theorem Caps.entry {l u} (hc : Caps l u x) (s : ∀ i, S i) :
    Raw.Caps l u (entry x s) :=
  hc.mono fun _ h => h _

variable [Arena.Facts]

theorem live_center (hr : G.Reg x) (hb : ∃ l u, Caps l u x)
    (hx : ∀ s, (entry x s).Live) :
    (G.center x).Live := by
  obtain ⟨_, _, hc⟩ := hb
  refine ⟨⟨_, _, hc.center hr⟩, ?_, ?_⟩
  · obtain ⟨s, h⟩ := defect_center hr hr (fun _ => id)
    exact le_antisymm (h.trans_eq (hx s).self_id) (Raw.defect_nonneg ..)
  · obtain ⟨s, h⟩ := defect_center hr hr (fun _ a => -a)
    exact le_antisymm (h.trans_eq (hx s).self_neg) (Raw.defect_nonneg ..)

variable [∀ i, Alphabet (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]

structure Good (G : AverageRule B S) (x : Family B S X) (a : (∀ i, S i) → Obj B X) : Prop where
  reg : G.Reg x
  bounded : ∃ l u, Caps l u x
  shows (s : ∀ i, S i) : (entry x s).Shows (a s)

/-- Object w is the mean of the family a. -/
def ArithmeticOrbits (G : AverageRule B S) (a : (∀ i, S i) → Obj B X) (w : Obj B X) : Prop :=
  ∃ x, G.Good x a ∧ (G.center x).Shows w

variable {a : (∀ i, S i) → Obj B X}

theorem Good.live (hx : G.Good x a) : (G.center x).Live :=
  live_center hx.reg hx.bounded (fun s => (hx.shows s).live)

theorem Good.mean (hx : G.Good x a) :
    G.ArithmeticOrbits a (G.center x).obj :=
  ⟨x, hx, hx.live.shows⟩

theorem mean_const (G : AverageRule B S) (w : Obj B X) : G.ArithmeticOrbits (fun _ => w) w := by
  obtain ⟨_, _, hc⟩ := w.live_rep.bounded
  refine ⟨fun i _ => w.rep i, ⟨Eventually.of_forall fun i => G.reg_const _,
    ⟨_, _, hc.mono fun _ h _ => h⟩, fun _ => w.shows⟩, ?_⟩
  have e : G.center (fun i _ => w.rep i) = w.rep := funext fun i => G.apply_const _
  rw [e]
  exact w.shows

namespace ArithmeticOrbits

variable {b : (∀ i, S i) → Obj B Y} {u : Obj B X} {v : Obj B Y}

theorem length (ha : G.ArithmeticOrbits a u) (hb : G.ArithmeticOrbits b v) :
    ∃ s, u.length - v.length ≤ (a s).length - (b s).length := by
  obtain ⟨x, hx, hx'⟩ := ha
  obtain ⟨y, hy, hy'⟩ := hb
  obtain ⟨s, h⟩ := length_center hx.reg hy.reg
  rw [hx'.length_eq, hy'.length_eq, (hx.shows s).length_eq, (hy.shows s).length_eq] at h
  exact ⟨s, h⟩

theorem length_eq (ha : G.ArithmeticOrbits a u) (hb : G.ArithmeticOrbits b v)
    {d} (h : ∀ s, (a s).length - (b s).length = d) :
    u.length - v.length = d := by
  obtain ⟨s, hs⟩ := ha.length hb
  obtain ⟨t, ht⟩ := hb.length ha
  linarith [h s, h t]

variable {f : ∀ i, X i → Y i}

theorem defect (ha : G.ArithmeticOrbits a u) (hb : G.ArithmeticOrbits b v) (hf : B.QuasiAdditive f) :
    ∃ s, Obj.defect f u v ≤ Obj.defect f (a s) (b s) := by
  obtain ⟨x, hx, hx'⟩ := ha
  obtain ⟨y, hy, hy'⟩ := hb
  obtain ⟨s, h⟩ := defect_center hx.reg hy.reg f
  rw [hx'.defect_eq hy' hf, (hx.shows s).defect_eq (hy.shows s) hf] at h
  exact ⟨s, h⟩

theorem map (ha : G.ArithmeticOrbits a u) (hb : G.ArithmeticOrbits b v)
    (h : ∀ s, Obj.Map f (a s) (b s)) : Obj.Map f u v := by
  have hf := (h G.pick).quasi
  obtain ⟨s, hs⟩ := ha.defect hb hf
  exact Obj.map_of_nonpos hf (hs.trans_eq (h s).vanishes)

variable {a' : (∀ i, S i) → Obj B X} {u' : Obj B X}

theorem mono (ha : G.ArithmeticOrbits a u) (ha' : G.ArithmeticOrbits a' u')
    (h : ∀ s, a s ≤ a' s) : u ≤ u' :=
  Obj.le_of_map_id (ha'.map ha (fun s => Obj.map_of_le (h s)))

theorem unique (ha : G.ArithmeticOrbits a u) (ha' : G.ArithmeticOrbits a u') : u = u' :=
  le_antisymm (ha.mono ha' (fun _ => le_rfl)) (ha'.mono ha (fun _ => le_rfl))

theorem shows (ha : G.ArithmeticOrbits a u) (hx : G.Good x a) : (G.center x).Shows u :=
  ⟨hx.live, hx.mean.unique ha⟩

theorem mem (ha : G.ArithmeticOrbits a u) {w z} (h : ∀ s, a s ∈ Icc w z) : u ∈ Icc w z :=
  ⟨(G.mean_const w).mono ha (fun s => (h s).1), ha.mono (G.mean_const z) (fun s => (h s).2)⟩
