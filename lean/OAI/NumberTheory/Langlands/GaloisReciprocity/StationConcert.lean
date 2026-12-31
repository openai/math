module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Glyph
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Narrow
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Scalar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.PNT.Primes
import OAI.NumberTheory.Langlands.PNT.HasPrimeLaw.Windows

/-!
# Uniform estimates for probing cheap glyphs

Also for Pose.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Arith Fwd Filter
open scoped Topology Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Terrain}

/-- A probe for slots at length ≤ t.L, rich enough to work for all
approximation budgets. -/
structure Swift (t : Terrain) (q : Probe L) : Prop extends q.Valid where
  room : t.L ≤ L
  fits (i : Probe.Index) : (q.high i).band.len ≤ t.L
  swift (f : ℝ → ℝ) :
    Tendsto (fun k => (q.ref k).age * f (q.ref k).band.len) q.outer (𝓝 0)

abbrev Terrain.shortFrame (B : Box L) (h : B.band.len ≤ t.L) : t.Frame L :=
  ⟨B, by linarith [t.L_pos]⟩

abbrev Swift.frame {q : Probe L} (h : Swift t q) (i : Probe.Index) : t.Frame L :=
  Terrain.shortFrame (q.high i) (h.fits i)

def Tone (t : Terrain) (T : ETape P L) (x : Glyph t T) (ρ : ℝ) : Prop :=
  x.Pure .full ∧ x.Cheap .full 1 ∧ ∀ B w, rk (x B w) = ρ * B.val.mass

variable {T : ETape P L}

def Tone.Offer (x : Glyph t T) (B : t.Frame L) (w ε c : ℝ) : Prop :=
  ∃ y ≤ (T.evG B w).range,
    dist y ((T.evG B w).push (x B w)) ≤ ε ∧ Paid (T.T w) y c

structure Concert.Tariff (T : ETape P L) (w : ℝ) (t : Terrain) : Prop where
  scalar (B : Box L) (hb : B.mass ≤ w) :
    ∃ M, ∀ d, Paid (T.T w) (T.evG (B.shift d) w).range (M * Real.exp d)
  marker {x ρ} (hx : Tone t T x ρ) (B : Box L) (hB : B.band.len ≤ t.L)
      (hb : B.mass ≤ w) (ε) (he : 0 < ε) :
    ∃ M, ∀ d, Tone.Offer x
      (Terrain.shortFrame (B.shift d) (by simpa using hB)) w ε (M * Real.exp d)
  efficient {q} (hq : Swift t q) {x ρ} (hx : Tone t T x ρ) (ε) (he : 0 < ε) :
    ∀ᶠ k in q.outer, ∀ n, Tone.Offer x (hq.frame (k,n)) w
      (ε * (q.high (k,n)).mass) ((w * ρ + ε) * q.beta (k,n))

class ConcertAPI : Prop where
  exists_probe (t : Terrain) {L} (le : t.L ≤ L) (l : Ultrafilter ℤ)
    (large : (l : Filter ℤ) ≤ atTop) : ∃ q : Probe L, q.innerU = l ∧ Swift t q
  tariff {R : Arith} [Full R] {P : PrimePlaces R} {L} {T : ETape P L}
    (h : T.Valid) {t : Terrain} (le : t.L ≤ L) {w} (hw : 0 < w) :
    Concert.Tariff T w t

variable {M : ℝ}

abbrev Terrain.Frame.relax (B : t.Frame M) (h : M ≤ L) : t.Frame L :=
  ⟨B.val.relax h, B.property⟩

def Glyph.narrow (x : Glyph t T) (h : M ≤ L) : Glyph t (T.narrow h) :=
  fun B => x (B.relax h)

lemma Tone.narrow {x : Glyph t T} {ρ} (hx : Tone t T x ρ) (h : M ≤ L) :
    Tone _ _ (x.narrow h) ρ := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, fun B => hx.2.2 (B.relax h)⟩
  · intro p B
    exact hx.1.stable p (B := B.relax h)
  · intro B C
    exact hx.1.restrict (B := B.relax h) (C := C.relax h)
  · intro B C D w s
    exact hx.1.split (B := B.relax h) (C := C.relax h) (D := D.relax h)
      ⟨s.cle, s.dle, s.cage, s.dage, s.lo, s.mid, s.hi⟩
  · intro ε he
    obtain ⟨c, hc⟩ := hx.2.1 ε he
    exact ⟨c, fun B => hc (B.relax h)⟩

namespace Concert

/-- Width-dependent cost shift: amply caps degree at zero; approaches
the negative width slope on high slots. -/
def bias (X : Box L) (w : ℝ) : ℝ :=
  (11 * X.age - w) * X.band.lower

structure Noise (T : ETape P L) (w : ℝ) (t : Terrain) : Prop where
  cap (X : Box L) (y : (T.S X w).Cut) :
    (T.S X w).d y ≤ ↑(bias X w * rk y)
  quiet {q} (hq : Swift t q) {x ρ} (hx : Tone t T x ρ) (ε) (he : 0 < ε) :
    ∀ᶠ k in q.outer, ∀ n, let i := (k,n); let X := q.high i
      ∃ y : (T.S X w).Cut, dist (x (hq.frame i) w) y ≤ ε * X.mass ∧
        -(T.S X w).d y ≤ ↑(ε * q.beta i - bias X w * rk y)

end Concert

class AcousticAPI : Prop extends ConcertAPI where
  noise {R : Arith} [Full R] {P : PrimePlaces R} {L} {T : ETape P L}
    (h : T.Valid) {t : Terrain} {w} (hw : 0 < w) :
    Concert.Noise T w t


open Set PNT

/-- Good-prime mass needed on every probe. -/
lemma Terrain.horizon [PrimeTheorem] (t : Terrain) : Fwd.Horizon t.good := by
  intro a b ab
  let I (x : ℝ) := Ioo (x+a) (x+b)
  have h := PrimeTheorem.asymptotic.mass_window a b I
    (fun x => ⟨by linarith, subset_rfl, Ioo_subset_Icc_self⟩)
  rw [smul_eq_mul, mul_one] at h
  apply (h.comp tendsto_intCast_atTop_atTop).congr'
  obtain ⟨c,hc⟩ := (t.good_cofinite.image logPrime).bddAbove
  filter_upwards [tendsto_intCast_atTop_atTop.eventually (eventually_ge_atTop (c-a))]
    with n hn
  have fit (p : Nat.Primes) (hp : n+a < logPrime p) : p ∈ t.good := by
    by_contra ne
    have le : logPrime p ≤ c := hc ⟨p,ne,rfl⟩
    linarith
  have eq : primes.window (I n) = primesIn t.good a b n := by
    ext p
    rw [Size.mem_window _ bddAbove_Ioo, mem_primesIn]
    change n+a < logPrime p ∧ logPrime p < n+b ↔ _ ∧ a < _ ∧ _ < b
    constructor
    · exact fun h => ⟨fit p h.1, by linarith [h.1], by linarith [h.2]⟩
    · rintro ⟨-, h, k⟩; constructor <;> linarith
  rw [Function.comp_apply, Size.mass, eq]
  simp only [smul_eq_mul, mul_one]
  rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity
