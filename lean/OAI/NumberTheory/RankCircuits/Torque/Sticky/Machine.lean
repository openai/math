module

public import OAI.NumberTheory.RankCircuits.Torque.Sticky.Path
public import OAI.NumberTheory.RankCircuits.Torque.Velocity.Kit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sticky

open Velo Filter
open scoped Topology

variable {P : Type*} [Lattice P] [Zero P] [Kit P]

/-- Chart of jitter labels with additive layer ramp of strength a. -/
structure Screen (P : Type*) [Lattice P] [Zero P] [Kit P] where
  reads : ℝ → Label → P → Prop
  strand {a} (ha : 0 ≤ a) (A : Card) (k : ℝ) : ∃ x, reads a (A.stripe k) x
  mono' {a b f g x y} : reads a f x → reads b g y →
    (∀ i v z, |z| ≤ 1 → f i v z + |b-a| ≤ g i v z) → x ≤ y
  inf {a f g x y} : reads a f x → reads a g y → reads a (f ⊓ g) (x ⊓ y)
  sup {a f g x y} : reads a f x → reads a g y → reads a (f ⊔ g) (x ⊔ y)
  mid {a f g x y} : reads a f x → reads a g y → reads a (halfSum f g) (seg x y (1/2))
  trace {a b f g f' g' x y x' y'} : reads a f x → reads a g y →
    reads b f' x' → reads b g' y' →
    f-g = f'-g' → tr x - tr y = tr x' - tr y'
  control {ε : ℝ} : 0 < ε → ∃ δ > (0:ℝ), ∀ {a f g x y},
    reads a f x → reads a g y →
    (∀ i v z, |z| ≤ 1 → |f i v z - g i v z| ≤ δ * (1+v^2)) →
    D x y < ε

lemma Screen.mono (S : Screen P) {a f g x y} (h : S.reads a f x) (k : S.reads a g y)
    (l : ∀ i v z, |z| ≤ 1 → f i v z ≤ g i v z) : x ≤ y :=
  S.mono' h k fun i v z hz => by simpa using l i v z hz

lemma Screen.unique (S : Screen P) {a f x y} (h : S.reads a f x) (k : S.reads a f y) : x = y :=
  (S.mono h k fun _ _ _ _ => le_rfl).antisymm (S.mono k h fun _ _ _ _ => le_rfl)

/-- One short tick. -/
structure Tick (q : Round) (S : Screen P) (t h : ℝ) where
  kick : ℝ → P → P
  hit {s} (hs : IsSign s) {A : Card} {k x} :
    S.reads (q.ramp t) (A.stripe k) x →
    ∀ D, (A.pulse s t h).Sorted D h →
    S.reads (q.ramp (t+h)) ((A.kick s t h D).stripe k) (kick s x)
  step : P → P
  average (x) : step x = seg (kick 1 x) (kick (-1) x) (1/2)
  mono : Monotone step
  trace (x y) : tr (step x) - tr (step y) = tr x - tr y

/-- Local runnability with any desired price or feasibility
constraints folded into the reachable predicate. -/
structure Machine (q : Round) (S : Screen P) (reach : ℝ → P → Prop) : Prop where
  start : ∃ x, reach 0 x ∧ S.reads (q.ramp 0) (q.path 0) x
  idle {t u} : 0 ≤ t → t ≤ u → u ≤ q.c → ∀ x, reach t x → reach u x
  run {t h} : 0 ≤ t → 0 < h → t + h ≤ q.c →
    ∃ T : Tick q S t h, ∀ x, reach t x → reach (t+h) (T.step x)

variable {q : Round} {S : Screen P} {t h : ℝ}

private lemma tr_antisymm {x y : P} (l : x ≤ y) (p : tr x = tr y) : x = y :=
  l.eq_or_lt.resolve_right (fun u => (tr_strict u).ne p)


lemma Tick.split (T : Tick q S t h) {a b f g f' g' x y}
    (hx : S.reads a f x) (hy : S.reads a g y)
    (tx : S.reads b f' (T.step x)) (ty : S.reads b g' (T.step y))
    (d : g-f = g'-f') :
    S.reads b (f' ⊓ g') (T.step (x ⊓ y)) ∧
    S.reads b (f' ⊔ g') (T.step (x ⊔ y)) := by
  constructor
  · have e : T.step (x ⊓ y) = T.step x ⊓ T.step y := by
      refine tr_antisymm (le_inf (T.mono inf_le_left) (T.mono inf_le_right)) ?_
      rw [← sub_left_inj (a := tr (T.step x)), T.trace]
      apply S.trace (S.inf hx hy) hx (S.inf tx ty) tx
      rw [inf_sub, inf_sub, sub_self, sub_self, d]
    rw [e]
    exact S.inf tx ty
  · have e : T.step x ⊔ T.step y = T.step (x ⊔ y) := by
      refine tr_antisymm (sup_le (T.mono le_sup_left) (T.mono le_sup_right)) ?_
      symm
      rw [← sub_left_inj (a := tr (T.step x)), T.trace]
      apply S.trace (S.sup hx hy) hx (S.sup tx ty) tx
      rw [sup_sub, sup_sub, sub_self, sub_self, d]
    rw [← e]
    exact S.sup tx ty


/-- Any tick follows all strands at the given velocity. -/
lemma Round.strand_step (q : Round) (S : Screen P) {t} (ht : 0 ≤ t) (lt : t ≤ q.c) (v) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (T : Tick q S t h) k r x,
      S.reads (q.ramp t) (q.line k r t v) x →
      S.reads (q.ramp (t+h)) (q.line k r (t+h) v) (T.step x) := by
  filter_upwards [q.tick ht v, q.strand_sorted (Or.inl rfl) ht lt v,
    q.strand_sorted (Or.inr rfl) ht lt v] with h b p n T k r x hx
  rw [← b, T.average]
  exact S.mid (T.hit (Or.inl rfl) hx _ (p k r)) (T.hit (Or.inr rfl) hx _ (n k r))

namespace Round

variable (q)

def lo (t v r : ℝ) := q.line q.lip (-r) t v ⊓ q.line (-q.lip) (-r) t v

def hi (t v r : ℝ) := q.line q.lip r t v ⊔ q.line (-q.lip) r t v

lemma lo_eq (t v r i w z) :
    q.lo t v r i w z = q.path t i v z - r - q.lip*|w-v| := by
  change _ ⊓ _ = _
  rw [line_eq, line_eq, neg_mul, ← add_inf]
  have e (a : ℝ) : a ⊓ -a = -|a| := by
    change _ = -(a ⊔ -a)
    rw [neg_sup, neg_neg, inf_comm]
  rw [e, abs_mul, abs_of_pos q.lip_pos]
  rfl

lemma hi_eq (t v r i w z) :
    q.hi t v r i w z = q.path t i v z + r + q.lip*|w-v| := by
  change _ ⊔ _ = _
  rw [line_eq, line_eq, neg_mul, ← add_sup]
  change _ + |q.lip * (w - v)| = _
  rw [abs_mul, abs_of_pos q.lip_pos]

lemma enclose (t v) {r} (hr : 0 ≤ r) (i w z) (hz : |z| ≤ 1) :
    q.lo t v r i w z ≤ q.path t i w z ∧ q.path t i w z ≤ q.hi t v r i w z := by
  rw [lo_eq, hi_eq]
  constructor <;> linarith [abs_le.mp (q.lip_bound t i w v hz)]

lemma strand_points (S : Screen P) {t} (ht : 0 ≤ t) (v r) :
    ∃ x y, S.reads (q.ramp t) (q.line q.lip r t v) x ∧
      S.reads (q.ramp t) (q.line (-q.lip) r t v) y := by
  obtain ⟨x,hx⟩ := S.strand (q.ramp_nn ht) (q.strand q.lip r t v) q.lip
  obtain ⟨y,hy⟩ := S.strand (q.ramp_nn ht) (q.strand (-q.lip) r t v) (-q.lip)
  exact ⟨x,y,hx,hy⟩


lemma endpoints (S : Screen P) {t} (ht : 0 ≤ t) (v r) :
    ∃ x y, S.reads (q.ramp t) (q.lo t v r) x ∧ S.reads (q.ramp t) (q.hi t v r) y := by
  obtain ⟨_,_,a,b⟩ := q.strand_points S ht v (-r)
  obtain ⟨_,_,c,d⟩ := q.strand_points S ht v r
  exact ⟨_,_,S.inf a b, S.sup c d⟩

/-- Within the velocity barrier band (r is a tolerance). -/
def Band (S : Screen P) (t v r : ℝ) (x : P) : Prop :=
  ∃ l u, S.reads (q.ramp t) (q.lo t v r) l ∧ S.reads (q.ramp t) (q.hi t v r) u ∧ l ≤ x ∧ x ≤ u

lemma band_of_reads {t x} (ht : 0 ≤ t) (hx : S.reads (q.ramp t) (q.path t) x)
    {r} (hr : 0 ≤ r) (v) : q.Band S t v r x := by
  obtain ⟨l,u,hl,hu⟩ := q.endpoints S ht v r
  exact ⟨l,u,hl,hu, S.mono hl hx fun i w z hz => (q.enclose t v hr i w z hz).1,
    S.mono hx hu fun i w z hz => (q.enclose t v hr i w z hz).2⟩

lemma band_step (S : Screen P) {t} (ht : 0 ≤ t) (lt : t ≤ q.c) (v) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (T : Tick q S t h) r x, q.Band S t v r x →
      q.Band S (t+h) v r (T.step x) := by
  filter_upwards [q.strand_step S ht lt v] with h e T r x ⟨l,u,hl,hu,le,ge⟩
  have d k k' r' : q.line k r' t v - q.line k' r' t v =
      q.line k r' (t+h) v - q.line k' r' (t+h) v := by
    funext i w z
    simp only [Pi.sub_apply, line_eq]
    ring
  refine ⟨_,_,?_,?_, T.mono le, T.mono ge⟩
  · obtain ⟨_,_,a,b⟩ := q.strand_points S ht v (-r)
    rw [S.unique hl (S.inf a b)]
    exact (T.split a b (e T _ _ _ a) (e T _ _ _ b) (d ..)).1
  · obtain ⟨_,_,a,b⟩ := q.strand_points S ht v r
    rw [S.unique hu (S.sup a b)]
    exact (T.split a b (e T _ _ _ a) (e T _ _ _ b) (d ..)).2

lemma band_slack {t v r t' r' x} (h : q.Band S t v r x)
    (ht' : 0 ≤ t') (hr : r + 4*|t-t'| ≤ r') : q.Band S t' v r' x := by
  obtain ⟨l,u,hl,hu,le,ge⟩ := h
  obtain ⟨l',u',a,b⟩ := q.endpoints S ht' v r'
  refine ⟨_,_,a,b,(S.mono' a hl ?_).trans le, ge.trans (S.mono' hu b ?_)⟩
  · intro i w z hz
    rw [lo_eq, lo_eq]
    linarith [abs_le.mp (q.tick_bound t t' i v hz), q.ramp_sub t t']
  · intro i w z hz
    rw [hi_eq, hi_eq, abs_sub_comm (q.ramp t')]
    linarith [abs_le.mp (q.tick_bound t t' i v hz), q.ramp_sub t t']

end Round

end OAI.NumberTheory.RankCircuits.Sticky
