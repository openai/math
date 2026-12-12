module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.SimpleTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.GapCertificate
import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.PositiveFormulas
import OAI.NumberTheory.Transcendence.PeriodBounds.LabelOperators.Products
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.Matrices

/-!
# A PP test ruling out wins for the dyadic game

The proof uses the arithmetic orbit construction for iterated periods. For comparison: (t+r) vs. (T r + r);
in Seeds, ask their Volley to launch directly to the **last** r
bits of a band of length (T r + r), at the same time choosing
the placement of the band to insure a margin in amplitude but
also a contradiction. Change orientation (this also avoids
the multiple-chunk argument).

We work on labels. In the notation of Seeds, ask for equal answers
to the following size question between two packets:

* In each packet with state X and its transport Y to reference,
  form on (J = I × I) the state (Z) pulled back from (I)
  copies of Y along the matrix P.
* Push Z along the q row, outputting in just the first
  (label-low) r bits. Measure size. These are PP operations.
* Full size iff the map from Z along q reduced to r bits is an
  arrow to hot.

In either packet, with transport g, we can think of Z as the
pullback from copies of X along (A := (board g)P). Indeed g is
from reference (on wires), and board repeats its label-side matrix.

* At first packet, `launch` supplies x. We have, from X, arrows
  into a marker via each i-th slice row of x (using effectivity
  and smallness in amplitude). Thus an arrow from Z via
  (xᵀ A = 2^{T r} qᵀ) (congruence understood). Factoring
  through the last r bits of that marker (its hot zone), we deduce
  full size.
* At second packet, `receives` supplies u with A u = dot
  (identity matrix). There are arrows from a roof object to X
  along all the standard basis vectors, hence to Z via u.
  If full size, we get an arrow to hot along qᵀ u reduced,
  i.e. taking first r bits up to unit. Impossible since there
  the roof reads cold.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.InsertionMatch

open LimitStates DigitWindows SchwarzBounds Filter Matrix
open scoped Alphabet

public abbrev dyadic : Digit := ⟨2,Nat.prime_two⟩
attribute [local instance] dyadic
local notation "Z" => ℤ_[2]

public abbrev Key (I : Type) (K : ℕ → Region) :=
  fun n => CTag I (K n)

variable {S : Scale ℕ}
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "J" => (I × I)
local notation "Book" => Table S (fun _ : Unit => I)
variable {Γ : ℕ → Subgroup (GL I Z)}
variable (A : ∀ n, Card (Γ n))
variable (K L : ℕ → Region) [S.Brief K] [S.Brief L]

def slice (P : Matrix J J Z) (i : I) : Matrix I J Z :=
  of fun j k => P (i,j) k

def drives (n) : Key J K n →+ (I → Key I K n) :=
  AddMonoidHom.pi fun i => copP (K n) (slice (A n).P i)

def page (t : Book) : t.C.Obj (Key J K) :=
  t.C.back (drives A K) (t.C.packPi fun _ : I => t.read () K)

def asks (n) : Key J K n →+ Key Unit L n :=
  (fall _ (K n) (L n)).comp (copP (K n) (of fun _ : Unit => (A n).q))

def projectedPageSize (t : Book) : ℝ :=
  t.C.size (t.C.forward (asks A K L) (page A K t))

lemma both [Nonempty I] {l r} (read : S.Box K l r) (k : Gated S K) (j : Gated S L) :
    DoubleMeasurement {((),K)} (projectedPageSize (S := S) A K L) := by
  refine .size (.forward (asks A K L) (a := fun t => page A K t) ?_ j ?_)
  · exact .many (fun n i => copP (K n) (slice (A n).P i))
      (.read () read k rfl) k (fun _ _ => .copP ..)
  · exact fun _ => (.comp (.fall ..) (.copP ..))

lemma full (t : Book) : projectedPageSize A K L t = S.span (Key Unit L) ↔
    t.C.Map (asks A K L) (page A K t) ⊤ := by
  rw [projectedPageSize, ← t.C.le_forward_iff, ← t.C.size_top]
  constructor
  · exact fun h => (t.C.eq_of_size_le le_top h.ge).ge
  · intro h
    rw [le_top.antisymm h]

open scoped Kronecker

lemma slice_act (g : GL I Z) (P : Matrix J J Z) (i) :
    slice ((board g).val * P) i = g⁻¹.valᵀ * slice P i := by
  ext j k
  change (((1 : Matrix I I Z) ⊗ₖ g⁻¹.valᵀ) * P) (i,j) k = _
  simp [mul_apply, Fintype.sum_prod_type, Matrix.one_apply, slice]

variable {A K L}

/-- Reading taken with this transport. -/
@[expose] public def ReadingViaTransport (t : Book) (X : t.C.Obj (Key I K))
    (g : ℕ → GL I Z) : Prop :=
  t.read () K = t.C.run (fun n => relay (K n) (g n)) X

variable {t : Table S (fun _ : Unit => I)} {X : t.C.Obj (Key I K)} {g : ℕ → GL I Z}

def panel (A : ∀ n, Card (Γ n)) (g : ℕ → GL I Z) (n : ℕ) : Matrix J J Z :=
  (board (g n)).val * (A n).P

lemma to_page (take : ReadingViaTransport t X g) {V : Type} [Fintype V]
    (v : t.C.Obj (Key V K)) (B : ℕ → Matrix J V Z) :
    t.C.Map (fun n => copP (K n) (B n)) v (page A K t) ↔
    ∀ i : I, t.C.Map (fun n => copP (K n) (slice (panel A g n) i * B n)) v X := by
  rw [page, t.C.arrow_back_iff, LabelOperators.arrow_to_packPi, take]
  refine forall_congr' fun i => ?_
  let e n := relay (K n) (g n)
  change t.C.Map
    (fun n => (copP (K n) (slice (A n).P i)).comp (copP (K n) (B n)))
    v (t.C.run e X) ↔ _
  have key (n) : copP (K n) (slice (panel A g n) i * B n) =
      (e n).symm.toAddMonoidHom.comp
        ((copP (K n) (slice (A n).P i)).comp (copP (K n) (B n))) := by
    rw [panel, slice_act, Matrix.mul_assoc, copP_mul, copP_mul, ← relay_symm _ (g n)]
  simp only [key]
  refine ⟨(t.C.arrow_run_symm e X).comp, fun h => ?_⟩
  refine ((t.C.arrow_run e X).comp h).congr fun n => ?_
  exact AddMonoidHom.ext fun _ => (e n).apply_symm_apply _

lemma from_page (A : ∀ n, Card (Γ n)) (take : ReadingViaTransport t X g) (i : I) :
    t.C.Map (fun n => copP (K n) (slice (panel A g n) i)) (page A K t) X := by
  simpa only [Matrix.mul_one] using
    ((to_page (A := A) take (page A K t) (fun _ => 1)).mp
      (by simp only [copP_one]; exact t.C.arrow_id_iff.mpr le_rfl) i)

def part (x : J → ℤ) (i : I) : Matrix Unit I Z :=
  of fun _ j => x (i,j)

omit [DecidableEq I] in
lemma parts (x : J → ℤ) (P : Matrix J J Z) :
    (∑ i, part x i * slice P i) = of fun _ => (Int.cast ∘ x) ᵥ* P := by
  ext r k
  rw [Matrix.sum_apply, of_apply, vecMul, dotProduct, Fintype.sum_prod_type]
  rfl

variable {c T : ℕ}

/-- Marker input. -/
@[expose] public def Torch (L : ℕ → Region) [S.Brief L] (r : ℕ → ℕ) (c T : ℕ)
    (C : LabelOperators S) (X : C.Obj (Key I K)) : Prop :=
  ∃ M : C.Obj (Key Unit K), C.back (fun n => rise _ (L n) (K n)) M = ⊤ ∧
    ∀ f : ℕ → Matrix Unit I ℤ, (∀ n i j, 2 ^ (c*r n) * (f n i j).natAbs ≤ 2 ^ (T*r n)) →
      C.Map (fun n => copZ (K n) (f n)) X M

variable (A)

/-- Color/transport alignment. -/
@[expose] public def Hits (n : ℕ) (g : ℕ → GL I Z) (j : Γ n) : Prop :=
  ∃ h : g n ∈ Γ n, (A n).color ⟨_, h⟩ = (A n).color j

variable {A}

theorem launch (take : ReadingViaTransport t X g)
    (len : ∀ n, (K n).len = T * (A n).r + (A n).r)
    (lt : ∀ n, (L n).len = (A n).r)
    (win : ∀ᶠ n in S.U, Win c T (A n)) (hits : ∀ᶠ n in S.U, Hits A n g 1)
    (torch : Torch L (fun n => (A n).r) c T t.C X) :
    projectedPageSize A K L t = S.span (Key Unit L) := by
  have key (n) : ∃ x : J → ℤ,
      (∀ j, 2 ^ (c*(A n).r) * (x j).natAbs ≤ 2 ^ (T*(A n).r)) ∧
      (Win c T (A n) ∧ Hits A n g 1 →
        let h := PadicInt.toZModPow (p := 2) (K n).len
        h ∘ ((Int.cast ∘ x) ᵥ* panel A g n) =
          h ∘ ((2 ^ (T*(A n).r) : Z) • (A n).q)) := by
    by_cases e : Win c T (A n) ∧ Hits A n g 1
    · obtain ⟨hwin, mem, col⟩ := e
      rw [len]
      obtain ⟨x,hx,xq⟩ := hwin.launch _ col
      exact ⟨x,hx,fun _ => xq⟩
    exact ⟨0,by simp,fun h => (e h).elim⟩

  choose x hx xq using key
  obtain ⟨M, hM, mx⟩ := torch
  rw [full, ← hM, t.C.arrow_back_iff]
  have arrows (i) :
      t.C.Map (fun n => copP (K n) (part (x n) i * slice (panel A g n) i)) (page A K t) M := by
    rw [funext (fun n => copP_mul (K n) (part (x n) i) (slice (panel A g n) i))]
    refine LabelOperators.Map.comp (b := X) ?_ (from_page A take i)
    refine (mx (fun n => of fun _ j => x n (i,j)) (fun _ _ _ => hx ..)).congr fun n => ?_
    exact (copP_int ..).symm
  refine (LabelOperators.Map.sum (s := Finset.univ) fun i _ => arrows i).congr' ?_
  filter_upwards [win.and hits] with n good
  rw [Finset.sum_apply, ← copP_sum, parts, asks, ← copP_through _ _ (by rw [len,lt]; omega),
    len, lt, Nat.add_sub_cancel, copP_eq, copP_eq]
  exact congrArg cop (Matrix.ext fun _ j => congrFun (xq n good) j)

@[expose] public def pin (i : I) : Matrix I Unit ℤ :=
  of fun j _ => if i = j then 1 else 0

/-- Roof input. -/
@[expose] public def ThermalShift (L : ℕ → Region) [S.Brief L]
    (C : LabelOperators S) (X : C.Obj (Key I K)) : Prop :=
  ∃ M : C.Obj (Key Unit K), C.forward (fun n => fall _ (K n) (L n)) M = ⊥ ∧
    ∀ i, C.Map (fun n => copZ (K n) (pin i)) M X

theorem receive (take : ReadingViaTransport t X g)
    (room : 0 < S.span (Key Unit L))
    (win : ∀ᶠ n in S.U, Win c T (A n))
    (hits : ∀ᶠ n in S.U, Hits A n g (A n).spot)
    (roof : ThermalShift L t.C X) :
    projectedPageSize A K L t ≠ S.span (Key Unit L) := by
  intro bad
  have hot := (full ..).mp bad
  have hit : ∀ᶠ n in S.U, ∃ u : J → Z,
      panel A g n *ᵥ u = dot ∧ IsUnit ((A n).q ⬝ᵥ u) := by
    filter_upwards [win,hits] with n hn e
    obtain ⟨mem,col⟩ := e
    change OAI.NumberTheory.Transcendence.IteratedPeriods.OrbitBounds.HasUnitFactorization dot (A n).P (A n).q (board (g n))
    exact hn.receives ⟨_,mem⟩ col
  obtain ⟨s,hs,h⟩ := eventually_iff_exists_mem.mp hit
  choose! u hu' using h
  have hu := Eventually.mono (show ∀ᶠ n in S.U, n ∈ s from hs) hu'

  let U n : Matrix J Unit Z := of fun j _ => u n j
  obtain ⟨M, hM, pinmap⟩ := roof
  have umap : t.C.Map (fun n => copP (K n) (U n)) M (page A K t) := by
    rw [to_page take]
    refine fun i => (pinmap i).congr' ?_
    filter_upwards [hu] with n un
    rw [← copP_int]
    refine congrArg _ (Matrix.ext fun j _ => ?_)
    change _ = (panel A g n *ᵥ u n) (i,j)
    rw [un.1]
    simp [dot, one_apply, pin]
  -- The arrow along q taking first r bits, composed with U,
  -- factors through first r bits; thus hot there up to a unit.
  let W n : Matrix Unit Unit Z := (of fun _ => (A n).q) * U n
  have wmap : t.C.Map (fun n => copP (L n) (W n)) (⊥ : t.C.Obj (Key Unit L)) ⊤ := by
    rw [← hM, t.C.arrow_forward_iff]
    refine (hot.comp umap).congr fun n => ?_
    rw [asks, AddMonoidHom.comp_assoc, ← copP_mul]
    exact AddMonoidHom.ext fun _ => fall_opP ..
  -- Cancel.
  let R n : Matrix Unit Unit Z := of fun _ _ => Ring.inverse ((A n).q ⬝ᵥ u n)
  have inv : t.C.Map (fun n => copP (L n) (R n)) ⊤ ⊤ := t.C.arrow_top ..

  have eq : (⊤ : t.C.Obj (Key Unit L)) = ⊥ := by
    refine le_antisymm ?_ bot_le
    refine t.C.arrow_id_iff.mp ((inv.comp wmap).congr' ?_)
    filter_upwards [hu] with n un
    have eq : R n * W n = 1 := by
      ext ⟨⟩ ⟨⟩
      rw [mul_apply, Fintype.sum_unique, one_apply_eq]
      exact Ring.inverse_mul_cancel _ un.2
    rw [← copP_mul, eq, copP_one]
  rw [← t.C.size_top, eq, t.C.size_bot] at room
  exact (lt_irrefl _ room)

variable (A)

public theorem test
    (len : ∀ n, (K n).len = T * (A n).r + (A n).r)
    (lt : ∀ n, (L n).len = (A n).r)
    (room : 0 < S.span (Key Unit L))
    {l r} (read : S.Box K l r) (k : Gated S K) (j : Gated S L)
    (win : ∀ᶠ n in S.U, Win c T (A n)) :
    ∃ q : Book → ℝ, DoubleMeasurement {((),K)} q ∧
      (∀ (t : Book) {X : t.C.Obj (Key I K)} {g}, ReadingViaTransport t X g →
        (∀ᶠ n in S.U, Hits A n g 1) →
        Torch L (fun n => (A n).r) c T t.C X → q t = S.span (Key Unit L)) ∧
      (∀ (t : Book) {X : t.C.Obj (Key I K)} {g}, ReadingViaTransport t X g →
        (∀ᶠ n in S.U, Hits A n g (A n).spot) →
        ThermalShift L t.C X → q t ≠ S.span (Key Unit L)) :=
by
  have : Nonempty I := by
    obtain ⟨n,w⟩ := win.exists
    obtain ⟨u,_,p⟩ := w.receives (A n).spot rfl
    by_contra! h
    exact p.ne_zero (by simp [dotProduct])
  exact ⟨projectedPageSize A K L, both A K L read k j,
    fun _ {_} {_} t => launch t len lt win, fun _ {_} {_} t => receive t room win⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.InsertionMatch
