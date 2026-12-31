module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Drawer.Envelope
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Installments

/-!
# The pressure statements directly on envelope lattices

Length semantics. Same units (including rank unit) as in the
assay. Here the derivative statements are literally on
(relative) lengths of lattices.

Read:

* `Drawer.Tail` — rank (`force:tail-eq`) and energy (`force:energy-eq`).
* `Drawer.Absolute` — constant-ceiling bound and saturation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Drawer

open Wall AG Filter
open scoped Topology

variable {I : Type} {Y : I → Type} {Ω : Type} [MeasurableSpace Ω]
variable {L : I → Type*} [∀ i, Lattice (L i)] [∀ i, Ranked (L i)] [∀ i, BT (L i)]
variable (d : Drawer Y L) (a : Assay Y Ω) (q : Filter I)

/-- Translation toward larger lattices. -/
def up (x : (∀ i, L i)) (t : ℝ) : (∀ i, L i) := fun i => shift (x i) t

def Window (x : (∀ i, L i)) : Prop :=
  ∃ H, ∀ᶠ i in q, d.o i ≤ x i ∧ x i ≤ shift (d.o i) H

/-- Length of `(x ∨ y)/y` by representatives. See FiniteLength. -/
def D (x y : (∀ i, L i)) : ℝ :=
  limUnder q (toll a x y)

def FiniteLength (x y : (∀ i, L i)) : Prop :=
  Tendsto (toll a x y) q (𝓝 (D a q x y))

/--
Constant ceilings in force:tail and force:unary.
Parameter V = total zero-height mass.
-/
structure Absolute (V : ℝ) (unary : Prop) : Prop where
  /-- Envelopes exist, even represented by a common lattice line. -/
  line : ∃ e : (∀ i, L i), (∀ᶠ i in q, e i ≤ d.o i) ∧
    ∃ z : Sample Y, ∀ c : ℝ,
      (∀ᶠ i in q, d.deposit (fun _ => c) z i = up e c i ⊔ d.o i) ∧
      d.Envelope a q (fun _ => c) (up e c ⊔ d.o) ∧ d.Window q (up e c ⊔ d.o)
  /-- The pressure is the length of the envelope. -/
  pressure (ℒ : ℝ → (∀ i, L i)) : (∀ c, d.Envelope a q (fun _ => c) (ℒ c)) →
    let P := fun c => D a q (ℒ c) d.o
    (∀ c, FiniteLength a q (ℒ c) d.o) ∧
    (∀ c, ∃ s ≤ V, HasDerivWithinAt P s (Set.Iio c) c) ∧
    (unary → ∀ c, 0 < c → P c = c * V ∧ HasDerivAt P V c)

variable {R : Roster} {S : Shape R} {A : Ordnance S} {X : A.Rig} (c : Column X)

local notation "Ht" => VDivR X.farm.param

/-- Vertical pressure in force:tail. -/
structure Tail (price : Ht → Price Y) : Prop where
  exists_window (h) : ∃ z : Sample Y, let x := d.deposit (price h) z
    d.Envelope a q (price h) x ∧ d.Window q x ∧
    FiniteLength a q x d.o
  finite (h g) {x y} : d.Envelope a q (price h) x → d.Envelope a q (price g) y →
    ∀ s u : ℝ, s ≤ u → FiniteLength a q (up x s) (up y u)
  rank (h g) {x y} : d.Envelope a q (price h) x → d.Envelope a q (price g) y →
    ∀ u : ℝ, 0 ≤ u → OpenWall X (Column.trigger X h g u) (c.polar h) →
    ∃ s ≤ c.bill h g u, HasDerivWithinAt
      (fun t => D a q (up x t) (up y u)) s (Set.Iio 0) 0
  /-- OpenWall at g with reverse trigger is free under order here, e.g.,
  at ordered heights for all touching valuations, or by zoning. -/
  energy (h g) {x y} : d.Envelope a q (price h) x → d.Envelope a q (price g) y →
    (∀ i, c.level g i ≤ c.level h i) →
    OpenWall X (g-h) (c.polar g) →
    (∀ t ∈ Set.Ioc (0:ℝ) 1, OpenWall X (h-g) (c.polar (g + t • (h-g)))) →
    Below a q y x ∧
    D a q x y ≤ ∫ t : ℝ in 0..1, ∑ i, c.level (h-g) i * c.mass (g + t • (h-g)) i

def Small : Prop :=
  ∀ᶠ i in q, ∀ x, d.E i x ≤ d.o i

open Duration

variable {d a q c} [q.NeBot] {r : I → Reading Ω} (R' : d.Receipt a q r)
variable {x y : (∀ i, L i)}

omit [∀ i, BT (L i)] in
lemma finiteLength {l : ℝ} (h : Tendsto (toll a x y) q (𝓝 l)) : FiniteLength a q x y :=
  show Tendsto _ _ (𝓝 (limUnder q (toll a x y))) from h.limUnder_eq.symm ▸ h

omit [q.NeBot] [∀ i, BT (L i)] in
lemma total_length {x y : ∀ i, L i} :
    D a q (x ⊔ y) y = D a q x y := by
  unfold D
  congr 1
  ext i
  simp only [toll, Pi.sup_apply, Duration.gap_sup, sup_idem, gap_self, add_zero]

omit [q.NeBot] in
lemma Envelope.congr {b} (hx : d.Envelope a q b x)
    (e : ∀ᶠ i in q, x i = y i) : d.Envelope a q b y := by
  refine ⟨fun p => (hx.1 p).congr' ?_, fun w hw => (hx.2 w hw).congr' ?_⟩ <;>
    (filter_upwards [e] with i hi; rw [toll,toll,hi])

include R'

theorem Receipt.absolute (sd : d.Small q) {V : ℝ} {unary : Prop}
    (upper : a.Upper q r V) (sat : unary → a.Saturates q r V) :
    d.Absolute a q V unary := by
  constructor
  · obtain ⟨z,e,k⟩ := R'.constant fun c => (upper c).1
    have he : ∀ᶠ i in q, e i ≤ d.o i := by
      filter_upwards [(k 0).2, sd] with i hi hi'
      rw [shift_zero] at hi
      apply le_trans (b := e i ⊔ d.o i) le_sup_left
      rw [← hi]
      exact choosePile_le.mpr ⟨le_rfl, fun x _ => by simpa using hi' x⟩
    refine ⟨e, he, z, fun c => ⟨(k c).2, (k c).1.congr (k c).2, max c 0, ?_⟩⟩
    filter_upwards [he] with i hi
    exact ⟨le_sup_right, sup_le
      ((shift_mono_left _ hi).trans (shift_mono_right _ (le_max_left ..)))
      (le_shift _ (le_max_right ..))⟩
  · intro ℒ he P
    have cost c := R'.length (upper c).1 (he c)
    have eq : P = fun c => a.pressure q r (fun _ => c) :=
      funext fun c => (cost c).limUnder_eq
    rw [eq]
    exact ⟨fun c => finiteLength (cost c), fun c => (upper c).2,
      fun u c hc => (sat u c hc).2⟩

variable {b p : Price Y}

omit [q.NeBot] in
lemma Receipt.displaced (rel : a.Relative q r b p)
    (hx : d.Envelope a q b x) (hy : d.Envelope a q p y)
    {t u : ℝ} (htu : t ≤ u) :
    Tendsto (toll a (up x t) (up y u)) q (𝓝 (a.difference q r b p (u-t))) := by
  refine (R'.excess _ rel hx hy (by linarith)).congr fun i => ?_
  rw [toll,toll]
  unfold up
  rw [← gap_shift_shift _ _ u, shift_shift]
  ring_nf

/-- Read any rank bound this way (e.g. the larger-union variant). -/
lemma Receipt.derivative (rel : a.Relative q r b p)
    (hx : d.Envelope a q b x) (hy : d.Envelope a q p y)
    {u V : ℝ} (hu : 0 ≤ u) (rk : a.Rank q r b p u V) :
    ∃ s ≤ V, HasDerivWithinAt
      (fun t => D a q (up x t) (up y u)) s (Set.Iio 0) 0 := by
  let f (s : ℝ) := a.difference q r b p (-s)
  obtain ⟨s,le,diff⟩ := rk.1
  have d₀ : HasDerivWithinAt f s (Set.Iio (-u)) (0-u) := by rwa [zero_sub]
  have d₁ : HasDerivWithinAt (fun t => t-u) 1 (Set.Iio 0) 0 :=
    (hasDerivWithinAt_id _ _).sub_const u
  have h := d₀.comp 0 d₁ (fun t (ht : t < 0) => Set.mem_Iio.mpr (by linarith))
  rw [mul_one] at h
  have eq {t} (ht : t ≤ 0) : D a q (up x t) (up y u) = f (t-u) := by
    unfold f
    rw [neg_sub]
    exact (R'.displaced rel hx hy (ht.trans hu)).limUnder_eq
  exact ⟨s,le,h.congr (fun _ ht => eq ht.le) (eq le_rfl)⟩

/-- Read any energy bound this way. -/
lemma Receipt.energy (rel : a.Relative q r p b) (rel' : a.Relative q r b p)
    (hy : d.Envelope a q p y) (hx : d.Envelope a q b x)
    {dV} (bill : a.Energy q r p b dV) :
    Below a q y x ∧ D a q x y ≤ dV := by
  constructor
  · have hyx := R'.excess 0 rel hy hx le_rfl
    simpa [Below, bill.inclusion] using hyx
  · have len := (R'.excess 0 rel' hx hy le_rfl).limUnder_eq
    simp only [neg_zero, shift_zero] at len
    rw [D,len,bill.quotient]
    exact bill.pressure

theorem Receipt.tail (sd : d.Small q) {price : Ht → Price Y} (ok : c.C.Honest)
    (bounded : ∀ h, ∃ H, ∀ y, price h y ≤ H)
    (story : c.Story a q r price) :
    d.Tail a q c price where
  exists_window h := by
    have reg := (story.relative h h).regular₁
    obtain ⟨z,hz⟩ := R'.exists_envelope _ reg
    refine ⟨z,hz,?_,finiteLength (R'.length reg hz)⟩
    obtain ⟨H,hH⟩ := bounded h
    refine ⟨max H 0, ?_⟩
    filter_upwards [sd] with i hi
    refine ⟨le_deposit .., choosePile_le.mpr ⟨le_shift _ (le_max_right ..), fun x _ => ?_⟩⟩
    exact (shift_mono_left _ (hi x)).trans
      (shift_mono_right _ ((hH _).trans (le_max_left ..)))
  finite h g _ _ hx hy _ _ le :=
    finiteLength (R'.displaced (story.relative h g) hx hy le)
  rank h g _ _ hx hy u hu open_ :=
    R'.derivative (story.relative h g) hx hy hu (story.rank h g u hu open_)
  energy h g _ _ hx hy order free wall := by
    have bill := story.comparison h g order free wall
    rw [c.integral ok]
    exact R'.energy (story.relative g h) (story.relative h g) hy hx bill

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Drawer
