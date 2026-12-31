module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Interval

/-!
# Constraint from the x-edge at the y factor

Let t = false refer to the original y-step (the second step of x, y),
and t = true to the new y-step (first of y, x). The x-edge relates the
two starting lattices, and in the same way relates the two arrivals.
Here we extract its elementary interval in the signed order and
give its effect on choices of y-step in each direction.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
open AG

variable {n : ℕ} {E : Type} (x y : Step n E)

open Classical in
/-- x-rank at one factor. -/
def share (i : E) : ℕ := if i = x.factor then x.rank else 0

/-- t is direct if the x-edge reads from t to the opposite in the
y direction (the reversed x-edge is used if t = false). -/
def direct : Bool := x.down == y.down

def offset (t : Bool) : ℤ :=
  if t = direct x y then 0 else delta y.down

def width (t : Bool) : ℕ :=
  if t = direct x y then share x y.factor else n - share x y.factor

lemma share_le (i : E) : share x i ≤ n := by
  unfold share
  split
  · exact x.rank_le
  · omega

private lemma opp {t d : Bool} (h : t ≠ d) : (!t) = d := by
  cases t <;> cases d <;> simp_all

lemma width_sum (t : Bool) : width x y t + width x y (!t) = n := by
  unfold width
  have := share_le x y.factor
  generalize direct x y = d
  cases d <;> cases t <;> simp <;> omega

lemma offset_sum (t : Bool) : offset x y t + offset x y (!t) = delta y.down := by
  unfold offset
  generalize direct x y = d
  cases d <;> cases t <;> simp

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p]
  {H L M N : Lat p n A}

/-- The x-edge condition at the y factor, for H on side t and L opposite. -/
def Band (t : Bool) (H L : Lat p n A) : Prop :=
  Span y.down (width x y t) H (shrinkBy (offset x y t) L)

variable {x y} {t : Bool}

lemma Band.swap (b : Band x y t H L) : Band x y (!t) L H := by
  unfold Band at *
  have := width_sum x y t
  rw [← Span.scale_iff (offset x y t), ← shrinkBy_add, offset_sum,
    show width x y (!t) = n - width x y t by omega]
  exact b.rotate

lemma band_true : Band x y true H L ↔ Span x.down (share x y.factor) H L := by
  by_cases e : x.down = y.down
  · simp [Band, width, offset, direct, e]
  · have w : Band x y true H L ↔ Band x y false L H := ⟨Band.swap, Band.swap⟩
    rw [w]
    have d : direct x y = false := by simp [direct, e]
    simpa [Band, width, offset, d, ← opp e] using (span_flip (d := x.down)
      (H := H) (P := L) (r := share x y.factor))

lemma Band.below (b : Band x y t H L) : Below y.down (shrinkBy (offset x y t) L) H :=
  Span.lo b

/-- Over a first step on the center, the opposite step chooses in this interval. -/
lemma Band.window (b : Band x y t H L)
    (m : Span y.down 1 H M) (c : Below y.down (shrinkBy (offset x y t) L) M) :
    Span y.down (width x y (!t) + 1) L (shrinkBy (offset x y (!t)) M) := by
  have := width_sum x y t
  rw [← Span.scale_iff (offset x y t), ← shrinkBy_add, offset_sum,
    show width x y (!t) = n - width x y t by omega]
  exact Span.width b m c

lemma Band.close (b : Band x y t H L)
    (m : Span y.down 1 H M) (c : Below y.down (shrinkBy (offset x y t) L) M)
    (s : Span y.down 1 L N) (u : Below y.down (shrinkBy (offset x y (!t)) M) N) :
    Band x y t M N :=
  Span.compatible b m (s.scale _) ((s.lo.scale _).trans c)
    (by rw [← offset_sum x y t, below_shift]; exact u)

lemma Band.away {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p]
    {H L M : Lat p n K}
    (b : Band x y t H L) (m : Span y.down 1 H M)
    (c : ¬ Below y.down (shrinkBy (offset x y t) L) M) :
    ∃ N, Span y.down 1 L N ∧ Band x y t M N ∧
      Below y.down (shrinkBy (offset x y (!t)) H) N ∧
      ∀ Z, Span y.down 1 L Z → Band x y t M Z → Z = N := by
  obtain ⟨N, s, v, u, uniq⟩ := Span.away b m c
  refine ⟨shrinkBy (-(offset x y t)) N, ?_, ?_, ?_, fun Z ms mb => ?_⟩
  · simpa [← shrinkBy_add] using s.scale (-(offset x y t))
  · unfold Band
    simpa [← shrinkBy_add] using v
  · rw [← below_shift (offset x y t), offset_sum, ← shrinkBy_add]
    simpa using u
  · rw [← uniq _ (ms.scale (offset x y t)) mb]
    simp [← shrinkBy_add]

omit [ZeroCast A p] [PerfectRing A p] in
lemma edge_test {L M : Lats p n E A} :
    Lats.Edge x L M ↔ Span x.down x.rank (L x.factor) (M x.factor) ∧
      ∀ i ≠ x.factor, L i = M i :=
  ⟨fun h => ⟨by cases e : x.down <;> simpa [e, Span] using h.active, h.inactive⟩,
   fun h => ⟨by cases e : x.down <;> simpa [e, Span] using h.1, h.2⟩⟩

lemma edge_factors {L M : Lats p n E A} :
    Lats.Edge x L M ↔ ∀ i, Span x.down (share x i) (L i) (M i) := by
  rw [edge_test]
  constructor
  · rintro ⟨a, b⟩ i
    by_cases e : i = x.factor
    · simpa [share, e] using a
    · simpa [share, e, span_zero] using b i e
  · exact fun h => ⟨by simpa [share] using h x.factor,
      fun i e => by simpa [share, e, span_zero] using h i⟩

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
