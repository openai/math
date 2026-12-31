module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Width
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Near
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Probe

/-!
# Windows of ordinary matrices

A `Codes` assertion lets us use a form in place of a matrix test in
the probe filter. This is stable under adding factors (to either side),
and reordering the inputs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open OC Filter AddMonoidAlgebra

variable {s : Scale} {X Y Z : Space s} {R : Type} [CommRing R]
variable {M N : Type} [AddCommMonoid M] [AddCommMonoid N]

abbrev Box (X : Space s) (M : Type) := (i : s.ι) → X.basis i ↪ M

def rect (a : Box X M) (c : Box Z N) : Box (X.tensor Z) (M × N) :=
  fun i => (a i).prodMap (c i)

def seg (s : Scale) (w : ℝ) : Box (line s w) PairN := fun _ => win _

def Codes (a : Box X M) (b : Box Y M) (A : Mat X Y R) (f : s.ι → R[M]) : Prop :=
  ∀ᶠ i in s.U, Fits (a i) (b i) (f i) ∧ cutM (a i) (b i) (f i) = A i

variable {a : Box X M} {b : Box Y M} {A : Mat X Y R} {f : s.ι → R[M]}

lemma Codes.left (h : Codes a b A f) (c : Box Z N) :
    Codes (rect a c) (rect b c) (Mat.tensor A (Mat.id Z)) (fun i => injL (f i)) := by
  classical
  filter_upwards [h] with i ⟨hi, he⟩
  refine ⟨hi.left (c i), ?_⟩
  ext
  rw [rect, rect, cutM_left, he, Mat.tensor_apply, Mat.id_apply]
  rfl

lemma Codes.right (h : Codes a b A f) (c : Box Z N) :
    Codes (rect c a) (rect c b) (Mat.tensor (Mat.id Z) A) (fun i => injR (f i)) := by
  classical
  filter_upwards [h] with i ⟨hi, he⟩
  refine ⟨hi.right (c i), ?_⟩
  ext
  rw [rect, rect, cutM_right, he, Mat.tensor_apply, Mat.id_apply]
  rfl

lemma Codes.seq {c : Box Z M} {B : Mat Y Z R} {g} (h : Codes a b A f)
    (k : Codes b c B g) : Codes a c (Mat.seq A B) (fun i => g i * f i) := by
  filter_upwards [h, k] with i ⟨hi, he⟩ ⟨ki, ke⟩
  exact ⟨ki.mul hi, by rw [hi.cutM_mul, he, ke]; rfl⟩

lemma Codes.unique {B : Mat X Y R} {g} (h : Codes a b A f) (k : Codes a b B g)
    (e : ∀ᶠ i in s.U, f i = g i) : ∀ᶠ i in s.U, A i = B i := by
  filter_upwards [h, k, e] with i ⟨_, he⟩ ⟨_, ke⟩ hi
  rw [← he, ← ke, hi]

lemma Codes.perm {c : Box Z N} (h : Codes a b A f) (e : M ≃+ N)
    (p : (i : s.ι) → Z.basis i ≃ X.basis i)
    (hp : ∀ i j, e (a i (p i j)) = c i j) :
    Codes c (fun i => (b i).trans e.toEquiv.toEmbedding)
      (Mat.seq (Mat.ofFn fun i => p i) A)
      (fun i => mapDomainRingHom _ e.toAddMonoidHom (f i)) := by
  classical
  filter_upwards [h] with i ⟨hi, he⟩
  constructor
  · refine On.embed hi e.toAddMonoidHom ?_
    intro a' ha b'
    obtain ⟨x, rfl⟩ := e.surjective b'
    change e x + e a' ∈ Set.range (c i) ↔ ∃ j, e (b i j) = e x
    rw [← map_add, Set.mem_range]
    simp_rw [← hp i, e.injective.eq_iff]
    exact ((p i).exists_congr_right (q := fun j => a i j = x + a')).trans (ha x)
  · ext j k
    rw [cutM_embed (u := a i) (v := b i) (P := True) (j := j) (i := p i k)]
    · simp [he, Mat.seq_apply, Matrix.mul_apply, Mat.ofFn_apply]
    · intro x
      change e (b i j) + e x = _ ↔ _
      rw [← hp, ← map_add, e.injective.eq_iff, and_true]

/-- Internal coincidence test of depth d. -/
def bar (s : Scale) (x y : R × R) (d : ℝ) (i : s.ι) : R :=
  detB x y ^ wid s i d

lemma bar_map {S : Type} [CommRing S] (σ : R →+* S) (x y : R × R) (d : ℝ) :
    (fun i => σ (bar s x y d i)) = bar s (pairMap σ x) (pairMap σ y) d := by
  funext i
  rw [bar, bar, map_pow, detB_map]

variable {x y z : R[M] × R[M]} {d d' l : ℝ}

lemma Codes.bar_left (h : Codes a b A (bar s x y d)) (c : Box Z N) :
    Codes (rect a c) (rect b c) (Mat.tensor A (Mat.id Z))
      (bar s (pairMap injL x) (pairMap injL y) d) := by
  rw [← bar_map]
  exact h.left c

lemma Codes.bar_right (h : Codes a b A (bar s x y d)) (c : Box Z N) :
    Codes (rect c a) (rect c b) (Mat.tensor (Mat.id Z) A)
      (bar s (pairMap injR x) (pairMap injR y) d) := by
  rw [← bar_map]
  exact h.right c

lemma Codes.bar_perm {c : Box Z N} (h : Codes a b A (bar s x y d)) (e : M ≃+ N)
    (p : (i : s.ι) → Z.basis i ≃ X.basis i)
    (hp : ∀ i j, e (a i (p i j)) = c i j) :
    ∃ b' : Box Y N,
      Codes c b' (Mat.seq (Mat.ofFn fun i => p i) A)
        (bar s (pairMap (mapDomainRingHom _ e.toAddMonoidHom) x)
          (pairMap (mapDomainRingHom _ e.toAddMonoidHom) y) d) := by
  rw [← bar_map]
  exact ⟨_, h.perm e p hp⟩

def Room (a : Box X M) (x : R[M] × R[M]) (d : ℝ) : Prop :=
  ∀ᶠ i in s.U, Covers (a i) x (wid s i d)

lemma Room.left (h : Room a x d) (c : Box Z N) :
    Room (rect a c) (pairMap injL x) d :=
  h.mono fun _ hi => hi.left _

lemma Room.right (h : Room a x d) (c : Box Z N) :
    Room (rect c a) (pairMap injR x) d :=
  h.mono fun _ hi => hi.right _

lemma Room.pow {q : ℕ} (h : Room a x ((2 * q : ℕ) * d)) (hd : 0 ≤ d) : Room a (x ^ q) d := by
  filter_upwards [h, wid_mul_nat s hd (2 * q)] with i hi he
  rw [he] at hi
  exact hi.pow

lemma Room.seg {w : ℝ} (h : d < w) (hd : 0 ≤ d) : Room (seg s w) (vars (R := R)) d :=
  (wid_lt s hd h).mono fun _ hi => covers_win hi

variable {L : Type} [Preorder L] [Bot L] {U V : L} {P : Lab X R L}

namespace Lab

def Sees (P : Lab X R L) (U : L) (a : Box X M) (f : s.ι → R[M]) : Prop :=
  ∀ᶠ p in P.field U, f p.i ∈ killsId (a p.i) p.T

lemma Reflects.test (h : P.Reflects A V) (ha : Codes a b A f) :
    U ≤ V ↔ P.Sees U a f := by
  rw [h U]
  apply eventually_congr
  filter_upwards [(P.fst U).eventually ha] with p ⟨hi, he⟩
  rw [Probe.holds, ← he]
  exact ⟨hi.kills, fun h' => kills_rows h' _⟩

lemma Sees.dvd {g} (h : P.Sees U a f) (hfg : ∀ᶠ i in s.U, f i ∣ g i) : P.Sees U a g := by
  filter_upwards [h, (P.fst U).eventually hfg] with p hp ⟨q, hq⟩
  rw [hq]
  exact Ideal.mul_mem_right _ _ hp

lemma Sees.flip (h : P.Sees U a (bar s x y d)) : P.Sees U a (bar s y x d) :=
  h.mono fun _ hp => Near.flip hp

lemma Sees.mono_bar (h : P.Sees U a (bar s x y d)) (he : d ≤ d') :
    P.Sees U a (bar s x y d') :=
  h.dvd ((wid_le s he).mono fun _ hi => pow_dvd_pow _ hi)

lemma Sees.through (hx : P.Sees U a (bar s x y d)) (hy : P.Sees U a (bar s y z d'))
    (hd : 0 ≤ d) (hd' : 0 ≤ d') (he : d + d' ≤ l)
    (ht : Codes a b A (bar s x z l)) (hr : Room b y l) :
    P.Sees U a (bar s x z l) := by
  have hs : ∀ᶠ i in s.U, wid s i d + wid s i d' ≤ wid s i l + 1 := by
    filter_upwards [wid_add s hd hd', wid_le s he] with i h₁ h₂
    omega
  filter_upwards [hx, hy, (P.fst U).eventually hs, (P.fst U).eventually ht,
      (P.fst U).eventually hr] with p hp hq hsum ⟨hi, _⟩ hc
  exact Near.through hp hq hsum hi hc

lemma Sees.chain (hx : P.Sees U a (bar s x y d)) (hy : P.Sees U a (bar s y z d'))
    (hi : irr y = ⊤) (hd : 0 ≤ d) (hd' : 0 ≤ d') :
    P.Sees U a (bar s x z (d + d')) := by
  filter_upwards [hx, hy, (P.fst U).eventually (wid_add s hd hd')] with p hp hq hs
  exact Near.trans hp hq hi (by omega)

/-- Scalars that die locally (e.g. valuation beyond the current reduction depth). -/
def Silence (P : Lab X R L) (r : s.ι → R) : Prop :=
  ∀ U, ∀ᶠ p in P.field U, p.holds (fun i => r i • Mat.id X i)

lemma Silence.sees {r} (h : P.Silence r) :
    P.Sees U a (fun i => cst (r i)) := by
  classical
  filter_upwards [h U] with p hp
  refine (Fits.cst ..).kills ?_
  have e : (cst (r p.i) : R[M]) = r p.i • (1 : R[M]) := by rw [← cst_mul, mul_one]
  rw [e, cutM_smul, cutM_one, ← Mat.id_apply X]
  exact hp

lemma Sees.frob (hx : P.Sees U a (bar s x y d)) {q : ℕ} (hq : q.Prime)
    (hq0 : P.Silence (fun i => (q : R) ^ wid s i l))
    (hl : 0 ≤ l) (hd' : 0 ≤ d') (hd : d ≤ q * d') :
    P.Sees U a (bar s (x ^ q) (y ^ q) (d' + l)) := by
  have hs : ∀ᶠ i in s.U, wid s i d ≤ q * wid s i d' := by
    filter_upwards [wid_le s hd, wid_mul_nat s hd' q] with i h e
    omega
  filter_upwards [hx, hq0.sees (U := U) (a := a), (P.fst U).eventually hs,
      (P.fst U).eventually (wid_add s hd' hl)] with p hp hq' hm he
  rw [map_pow, map_natCast] at hq'
  exact Near.frob hp hq hq' hm (by omega)

lemma Silence.bar {u v : R × R} (h : P.Silence (bar s u v d)) :
    P.Sees U a (Toric.bar s (pairMap cst u) (pairMap cst v) d) := by
  rw [← bar_map]
  exact h.sees

end Lab

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
