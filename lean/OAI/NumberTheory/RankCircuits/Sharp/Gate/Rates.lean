module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Stage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

namespace Stage

variable {K : Type} [Field K] {R : Stage K}
         {x y : R.A} {a b c d r s t : ℝ} {i : R.I}
         {P Q V : R.Port}

/-! ## Horizontal bounds -/

section
variable (R : Stage K)

/-- Project below. -/
def below (c : ℝ) := (hdir R.S).cut R.p c

/-- Project above. -/
def above (c : ℝ) := (-hdir R.S).cut R.p (-c)

/-- Horizontal upper bound (strict). For c = 0 the condition is dropped. -/
def Lt (c : ℝ) := R.under (hdir R.S) c

/-- Horizontal lower bound (strict). For c = 0 the condition is dropped. -/
def Gt (c : ℝ) := R.under (-hdir R.S) (-c)

/-- Horizontal upper bound. -/
def Le (c : ℝ) := R.cap (hdir R.S) c

/-- Horizontal lower bound. -/
def Ge (c : ℝ) := R.cap (-hdir R.S) (-c)

structure Rate (r : ℝ) (x : R.A) : Prop where
  ge : R.Ge r x
  le : R.Le r x

/-- Slice i has rate r. -/
def At (i : R.I) (r : ℝ) : Prop :=
  ∀ x, R.Rate r (R.slice i x)

/-- Forward support. -/
abbrev Pos := R.Ge 0

lemma split (hc : c ≠ 0) (x) : R.below c x + R.above c x = x :=
  (hdir _).split _ hc x
end

lemma lt_all : (R.Lt c).All := under_all Normal.horiz_pos
lemma gt_all : (R.Gt c).All := under_all Normal.horiz_neg
lemma le_all : (R.Le c).All := cap_all Normal.horiz_pos
lemma ge_all : (R.Ge c).All := cap_all Normal.horiz_neg

lemma lt_scalar : (R.Lt c).Scalar := under_scalar
lemma gt_scalar : (R.Gt c).Scalar := under_scalar
lemma le_scalar : (R.Le c).Scalar := cap_scalar
lemma ge_scalar : (R.Ge c).Scalar := cap_scalar

lemma lt_prod (hc : c ≠ 0) (hd : d ≠ 0) : (R.Lt c).Product (R.Lt d) (R.Lt (c+d)) :=
  under_prod hc hd

lemma gt_prod (hc : c ≠ 0) (hd : d ≠ 0) : (R.Gt c).Product (R.Gt d) (R.Gt (c+d)) := by
  unfold Gt
  rw [neg_add]
  exact under_prod (neg_ne_zero.mpr hc) (neg_ne_zero.mpr hd)

lemma le_prod : (R.Le c).Product (R.Le d) (R.Le (c+d)) := cap_prod

lemma ge_prod : (R.Ge c).Product (R.Ge d) (R.Ge (c+d)) := by
  unfold Ge
  rw [neg_add]
  exact cap_prod

lemma pos_prod : R.Pos.Product R.Pos R.Pos := by
  simpa only [add_zero] using (ge_prod (R := R) (c := 0) (d := 0))

lemma rate_one (R : Stage K) : R.Rate 0 1 := by
  refine ⟨?_, Ceiling.one⟩
  unfold Ge
  rw [neg_zero]
  exact Ceiling.one

lemma Tot.below {f} (h : R.Tot f x) (c) :
    R.Tot (fun i => R.below c (f i)) (R.below c x) :=
  h.cut _ _

lemma Tot.above {f} (h : R.Tot f x) (c) :
    R.Tot (fun i => R.above c (f i)) (R.above c x) :=
  h.cut _ _

lemma below_lt (R : Stage K) (c : ℝ) (x) : R.Lt c (R.below c x) :=
  fun hc => (Normal.below _ _ hc x).eq

lemma above_gt (R : Stage K) (c : ℝ) (x) : R.Gt c (R.above c x) :=
  fun hc => (Normal.below _ _ hc x).eq

lemma slice_below (R : Stage K) (i) (hc : c ≠ 0) :
    Function.Commute (R.slice i) (R.below c) :=
  R.slice_comm _ _ _ (Spectrum.isCell_half _ hc)

lemma slice_above (R : Stage K) (i) (hc : c ≠ 0) :
    Function.Commute (R.slice i) (R.above c) :=
  R.slice_comm _ _ _ (Spectrum.isCell_half _ (neg_ne_zero.mpr hc))

namespace Port.ok

lemma below (h : P x) (hc : c ≠ 0) : P (R.below c x) :=
  h.cut Normal.horiz_pos hc

lemma above (h : P x) (hc : c ≠ 0) : P (R.above c x) :=
  h.cut Normal.horiz_neg (neg_ne_zero.mpr hc)

lemma below_eq (h : R.Lt c x) (hc : c ≠ 0) : R.below c x = x := h hc
lemma above_eq (h : R.Gt c x) (hc : c ≠ 0) : R.above c x = x := h (neg_ne_zero.mpr hc)

lemma above_zero (h : R.Lt c x) (hc : c ≠ 0) : R.above c x = 0 := by
  simpa only [h.below_eq hc,add_eq_left] using R.split hc x

lemma below_zero (h : R.Gt c x) (hc : c ≠ 0) : R.below c x = 0 := by
  simpa only [h.above_eq hc,add_eq_right] using R.split hc x


lemma le (h : R.Lt c x) (hc : c ≠ 0) : R.Le c x :=
  ((under_iff hc).mp h).closure

lemma ge (h : R.Gt c x) (hc : c ≠ 0) : R.Ge c x :=
  ((under_iff (neg_ne_zero.mpr hc)).mp h).closure

lemma lt (h : R.Le c x) (e : c < d) : R.Lt d x :=
  fun hd => (h e hd).eq

lemma gt (h : R.Ge c x) (e : d < c) : R.Gt d x :=
  fun hd => (h (neg_lt_neg e) hd).eq

lemma le_mono (h : R.Le c x) (e : c ≤ d) : R.Le d x := Ceiling.mono h e
lemma ge_mono (h : R.Ge c x) (e : d ≤ c) : R.Ge d x := Ceiling.mono h (neg_le_neg e)

lemma conflict (h : R.Ge c x) (g : R.Le d x) (e : d < c) : x = 0 :=
  Ceiling.zero g h (by cash)

lemma gap (h : R.Ge c x) (g : R.Le d x) (ne : x ≠ 0) : c ≤ d :=
  le_of_not_gt (fun e => ne (h.conflict g e))

end Port.ok

namespace Rate

lemma unique (h : R.Rate r x) (g : R.Rate s x) (ne : x ≠ 0) : r = s :=
  le_antisymm (h.ge.gap g.le ne) (g.ge.gap h.le ne)

lemma slice (h : R.Rate r x) (i) : R.Rate r (R.slice i x) :=
  ⟨h.ge.slice i,h.le.slice i⟩

lemma high (h : R.Rate r x) (l t) : R.Rate r (R.high l t x) :=
  ⟨h.ge.high (ge_all l) _,h.le.high (le_all l) _⟩

lemma mul (h : R.Rate r x) (g : R.Rate s y) : R.Rate (r+s) (x*y) :=
  ⟨ge_prod h.ge g.ge, le_prod h.le g.le⟩

end Rate

lemma At.ge (h : R.At i r) (x : R.A) : R.Ge r (R.slice i x) := (h x).ge
lemma At.le (h : R.At i r) (x : R.A) : R.Le r (R.slice i x) := (h x).le

/-! ## Locating the rate -/

/-- A slice has a rate, if its frequencies cannot all sit strictly
above or strictly below the interval of interest. -/
lemma locate
    (hl : ∀ c, (∀ x, R.Le c (R.slice i x)) → a ≤ c)
    (hh : ∀ c, (∀ x, R.Ge c (R.slice i x)) → c ≤ b) :
    ∃ r, a ≤ r ∧ r ≤ b ∧ R.At i r := by
  let S := {c | ∀ x, R.Le c (R.slice i x)}
  have alt (c : ℝ) (hc : c ≠ 0) : c ∈ S ∨ ∀ x, R.Ge c (R.slice i x) := by
    rcases R.decides i c hc with g|g
    · exact Or.inl (fun x => (g x).closure)
    · exact Or.inr (fun x => (g x).closure)
  have hne : S.Nonempty := by
    let c := |b|+1
    have h : b < c := by dsimp [c]; cash
    exact ⟨c, (alt c (by dsimp [c]; cash)).resolve_right (fun g => h.not_ge (hh c g))⟩
  let r := sInf S
  have hb : BddBelow S := ⟨a,fun c => hl c⟩
  have le (x) : R.Le r (R.slice i x) := by
    intro d hd hd0
    obtain ⟨c,hc,hcd⟩ := exists_lt_of_csInf_lt hne hd
    exact hc x hcd hd0
  have ge (x) : R.Ge r (R.slice i x) := by
    intro d hd hd0
    obtain ⟨c,hc,hcr,hc0⟩ := nonzero_between (show -d < r by cash)
    have := (alt c hc0).resolve_left (fun h => hcr.not_ge (csInf_le hb h))
    exact this x (by cash : -c < d) hd0
  exact ⟨r,hl r le,hh r ge,fun x => ⟨ge x,le x⟩⟩

lemma bounded_slice (hl : R.Ge a (R.slice i x)) (hh : R.Le b (R.slice i x))
    (ne : R.slice i x ≠ 0) : ∃ r, a ≤ r ∧ r ≤ b ∧ R.At i r :=
  locate (fun _ h => hl.gap (h x) ne) (fun _ h => (h x).gap hh ne)

/-! ## Frequency slabs -/

def slab (R : Stage K) (a b : ℝ) : R.A →ₗ[K] R.A :=
  (R.above a).comp (R.below b)

lemma slab_gt (R : Stage K) (a b) (x) : R.Gt a (R.slab a b x) :=
  R.above_gt _ _

lemma slab_lt (R : Stage K) (ha : a ≠ 0) (b) (x) : R.Lt b (R.slab a b x) :=
  (R.below_lt _ _).above ha

lemma slice_slab (R : Stage K) (i) (ha : a ≠ 0) (hb : b ≠ 0) :
    Function.Commute (R.slice i) (R.slab a b) :=
  (R.slice_above i ha).comp_right (R.slice_below i hb)

lemma Rate.slab_eq (h : R.Rate r x) (ha : a ≠ 0) (hb : b ≠ 0) (l : a < r) (u : r < b) :
    R.slab a b x = x := by
  unfold Stage.slab
  rw [LinearMap.comp_apply,(h.le.lt u).below_eq hb,(h.ge.gt l).above_eq ha]

lemma Port.ok.slab (h : P x) (ha : a ≠ 0) (hb : b ≠ 0) :
    P (R.slab a b x) :=
  (h.below hb).above ha

lemma Port.ok.of_slab (h : P (R.slab a b x)) (ha : a ≠ 0) (hb : b ≠ 0)
    (l : a < r) (u : r < b) (hi : R.At i r) : P (R.slice i x) := by
  have := h.slice i
  rw [R.slice_slab i ha hb x,(hi x).slab_eq ha hb l u] at this
  exact this

lemma Port.slab (P : R.Port) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ i r, a ≤ r → r ≤ b → R.At i r → P (R.slice i x)) :
    P (R.slab a b x) := by
  apply P.of_slice
  intro i
  by_cases hz : R.slice i (R.slab a b x) = 0
  · rw [hz]; exact P.zero
  obtain ⟨r,l,u,hr⟩ := bounded_slice
    (((R.slab_gt a b x).ge ha).slice i)
    (((R.slab_lt ha b x).le hb).slice i) hz
  rw [R.slice_slab i ha hb x]
  exact (h i r l u hr).slab ha hb

/-- A positive-rate slice. -/
structure Point (R : Stage K) where
  i : R.I
  r : ℝ
  pos : 0 < r
  loc : R.At i r

abbrev Point.e (p : R.Point) := R.slice p.i

lemma Point.one (p : R.Point) : p.e 1 = 0 :=
  (p.loc 1).ge.conflict ((R.rate_one.slice p.i).le) p.pos

namespace Port

/-- Membership on positive slices. -/
def On (P : R.Port) (x : R.A) :=
  ∀ p : R.Point, P (p.e x)

namespace On

lemma slab (h : P.On x) (ha : 0 < a) (hb : 0 < b) :
    P (R.slab a b x) :=
  P.slab ha.ne' hb.ne' (fun i r l _ hr => h ⟨i,r,ha.trans_le l,hr⟩)

lemma zero : P.On 0 := by intro p; rw [map_zero]; exact P.zero
lemma one : P.On 1 := by intro p; rw [p.one]; exact P.zero

lemma add (h : P.On x) (g : P.On y) : P.On (x+y) := by
  intro p; rw [map_add]; exact (h p).add (g p)

lemma neg (h : P.On x) : P.On (-x) := by
  intro p; rw [map_neg]; exact (h p).neg

lemma sub (h : P.On x) (g : P.On y) : P.On (x-y) := by
  intro p; rw [map_sub]; exact (h p).sub (g p)

lemma sum {J : Type*} {f : J → R.A} {s : Finset J} (h : ∀ j ∈ s, P.On (f j)) :
    P.On (∑ j ∈ s, f j) := by
  intro p; rw [map_sum]; exact P.sum (fun j hj => h j hj p)

lemma smul (h : P.On x) (hp : P.Scalar) (s : K) : P.On (s • x) := by
  intro p; rw [map_smul]; exact hp (h p) s

end On

lemma ok.on (h : P x) : P.On x := fun _ => h.slice _

lemma on_of_slab (h : ∀ a b, 0 < a → a < b → P (R.slab a b x)) :
    P.On x := by
  intro p
  obtain ⟨a,ha,l⟩ := exists_between p.pos
  obtain ⟨b,u⟩ := exists_gt p.r
  exact (h a b ha (l.trans u)).of_slab ha.ne' (p.pos.trans u).ne' l u p.loc

end Port

/-! ## Markers -/

variable {l m : Line}

def Mark (R : Stage K) (l : Line) (a : ℝ) :=
  R.cap (l.tilt R.T 0) (-a)

lemma mark_safe (e : l.Compatible m) : (R.Mark l a).Safe m :=
  cap_safe (fun _ => e.symm.tilt _ _ _)

lemma mark_scalar : (R.Mark l a).Scalar := cap_scalar

lemma mark_prod :
    (R.Mark l a).Product (R.Mark l b) (R.Mark l (a+b)) := by
  unfold Mark; rw [neg_add]; exact cap_prod

lemma Port.ok.lower (h : R.Mark l b x) (e : a ≤ b) : R.Mark l a x :=
  Ceiling.mono h (neg_le_neg e)

lemma Port.ok.fork (h : R.Mark l a x) (e : l.Fork m) : R.Mark m a x :=
  Ceiling.cross h (e.site _ _)


lemma Port.ok.clash (h : R.Mark l a x) (g : R.Mark (-l) b x) (e : 0 < a+b) : x = 0 := by
  have eq := (l.flip R.T 0).1
  rw [neg_zero] at eq
  exact Ceiling.zero h (Ceiling.cross g eq) (by cash)

lemma Rate.untilt (h : R.Rate r x) (g : Ceiling (l.tilt R.T t) R.p 0 x) :
    R.Mark l (t*r) x := by
  have := g.tilt h.le h.ge 0
  rw [zero_sub,neg_mul,zero_add] at this
  exact this

lemma Rate.mark_high (h : R.Rate r x) (l t) :
    R.Mark l (t*r) (R.high l t x) :=
  (h.high _ _).untilt (R.high_bound ..)

lemma Rate.high_eq (h : R.Rate r x) (g : R.Mark l a x) (e : t*r < a) :
    R.high l t x = x := by
  have g' := g.high (mark_safe ((Line.Compatible.refl l).neg.symm)) (-t)
  have z := g'.clash (h.mark_high _ _) (by cash)
  simpa only [z,add_zero] using R.high_split l t x

lemma Rate.high_zero (h : R.Rate r x) (g : R.Mark (-l) b x) (e : -b < t*r) :
    R.high l t x = 0 :=
  (h.mark_high _ _).clash (g.high (mark_safe ((Line.Compatible.refl l).neg)) _) (by cash)

end Stage
end OAI.NumberTheory.RankCircuits.Sharp
