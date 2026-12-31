module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Block
public import OAI.NumberTheory.Langlands.TeichmullerDigits
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Exchange model local algebra

Paper 4 (`exchange:theorem`), API. The two tags are
`γ = p-[t]e₁, α = p-[t]e₂`, with `e₂-e₁` a unit; t is vertical and regular.
We work locally near t=0. For regularity on general rings we include the hypothesis
that γ and α are regular, automatic for standard tags (`eᵢ` Teichmüller).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open Langlands

open Langlands.AG
open Gauge (matrix)
open _root_.WittVector (constantCoeff teichmuller)

variable {p n : ℕ} {E R S : Type} [CommRing R] [CommRing S]
  (x y : Step n E)

/-- Read the quotient/subline of a rank one step in the numbered factor. -/
def probe (g : Gauge n E R) (i : Fin n) : R :=
  if y.down then matrix g⁻¹ y.factor y.zeroIdx i else matrix g y.factor i y.zeroIdx

/-- The center ideal for exchanging `x y`, read on zeroth-digit gauges. -/
def center (t : R) (g : Gauge n E R) : Ideal R :=
  Ideal.span (insert t (probe y g '' {i | x.blockPred y.factor y.down i}))

lemma probe_map (g : Gauge n E R) (f : R →+* S) (i : Fin n) :
    probe y (Gauge.map f g) i = f (probe y g i) := by
  unfold probe
  rw [← map_inv]
  split <;> rfl

lemma map_center (t : R) (g : Gauge n E R) (f : R →+* S) :
    (center x y t g).map f = center x y (f t) (Gauge.map f g) := by
  simp only [center, Ideal.map_span, Set.image_insert_eq, Set.image_image]
  simp_rw [← probe_map]

/-- Generator for the vertical term attached to one of the two blocks.
We use a chart `center=(u)` with `t=u*v`. -/
def dye (t u v : R) (e : E) (hi : Bool) : R := by
  classical
  let r := Fintype.card (x.BlockIdx e true)
  exact if e = y.factor then
    if hi = y.down then (if y.down then v else u)
    else if r = 0 then 1
    else t ^ (r-1) * (if y.down then u else v)
  else
    if hi = y.down then 1 else t ^ r

lemma dye_map (f : R →+* S) (t u v : R) (e : E) (hi : Bool) :
    dye x y (f t) (f u) (f v) e hi = f (dye x y t u v e hi) := by
  classical
  simp only [dye, apply_ite f, map_one, map_mul, map_pow]

structure Tile (p : ℕ) (R : Type) where
  t : R
  eg : WittVector p R
  ea : WittVector p R

variable [Fact p.Prime] (T : Tile p R)

def Tile.map (f : R →+* S) : Tile p S :=
  ⟨f T.t, WittVector.map f T.eg, WittVector.map f T.ea⟩

def Tile.γ : WittVector p R := p - teichmuller p T.t * T.eg
def Tile.α : WittVector p R := p - teichmuller p T.t * T.ea

structure Tile.Good : Prop where
  reg_t : IsRegular T.t
  unit : IsUnit (T.ea - T.eg)
  reg_γ : IsRegular T.γ
  reg_α : IsRegular T.α

lemma Tile.map_γ (f : R →+* S) : (T.map f).γ = WittVector.map f T.γ := by
  simp [Tile.map, Tile.γ]

lemma Tile.map_α (f : R →+* S) : (T.map f).α = WittVector.map f T.α := by
  simp [Tile.map, Tile.α]

/-- Saturated chart relation. u generates the center, v=t/u. -/
structure Chart (g : Gauge n E (WittVector p R)) (u v : R) : Prop where
  mul : T.t = u*v
  span : center x y T.t (Gauge.map constantCoeff g) = Ideal.span {u}

lemma Chart.map {x y : Step n E} {T : Tile p R} {g u v}
    (h : Chart x y T g u v) (f : R →+* S) :
    Chart x y (T.map f) (Gauge.map (WittVector.map f) g) (f u) (f v) where
  mul := show f T.t = _ by rw [h.mul, map_mul]
  span := by
    change center x y (f T.t) (Gauge.map f (Gauge.map constantCoeff g)) = _
    rw [← map_center, h.span, Ideal.map_span, Set.image_singleton]

/-- Special formula, up to a *common* unit. For high indices
(after dualization if needed), `X` is the homogeneous coordinate `probe₀/u`. -/
def Reads [PerfectRing R p] (d : Square n E (WittVector p R)) (u v : R) : Prop :=
  ∃ b : Rˣ, ∀ (i : Fin n) (X : R),
    (x.blockPred y.factor y.down i → constantCoeff (probe y d.g i) = u*X) →
    T.t ∣ constantCoeff (probe y d.a i) - b.val *
      (if x.blockPred y.factor y.down i then
        X + v * constantCoeff T.ea * (probe y d.g i).digit 1
      else
        v * constantCoeff (T.ea - T.eg) * constantCoeff (probe y d.g i))

/-- Entrywise subring control in bases and inverse bases. -/
def Controlled (B : Subring R) (g : Gauge n E R) : Prop :=
  (∀ e i j, matrix g e i j ∈ B) ∧ ∀ e i j, matrix g⁻¹ e i j ∈ B

/-- Operations sufficient in the solution formula.

`prune` allows inverse only when the argument is specially prepared to specialize
to a single Teichmüller lift. Separately include inverse of the basic unit `ea-eg`. -/
structure Tile.Toned (B : Subring (WittVector p R)) : Prop where
  eg : T.eg ∈ B
  ea : T.ea ∈ B
  gap (u : (WittVector p R)ˣ) : u.val = T.ea - T.eg → (u⁻¹).val ∈ B
  teich (a : R) : teichmuller p a ∈ B
  tail (a : WittVector p R) : (p : WittVector p R)*a ∈ B → a ∈ B
  prune (u : (WittVector p R)ˣ) (b : R) (a : WittVector p R) :
    IsUnit b → a ∈ B → u.val = teichmuller p b + teichmuller p T.t * a →
    (u⁻¹).val ∈ B

/-- Output of the local solution theorem. -/
structure Solution [PerfectRing R p] (g : Gauge n E (WittVector p R)) (u v : R)
    (d : Square n E (WittVector p R)) : Prop where
  left : d.g = g
  valid : d.Valid x y T.γ T.α
  reads : Reads x y T d u v
  det_a (e) : (matrix d.a e).det = 1
  det_c (e) : (matrix d.c e).det = 1
  toned (B : Subring (WittVector p R)) :
    T.Toned B → Controlled B g → Controlled B d.a ∧ Controlled B d.b ∧ Controlled B d.c

/-- Jump transport coefficient: up to a unit at the tag, its determinant is
the Teichmüller lift of the indicated dye. -/
structure Paint (d : Square n E (WittVector p R)) (u v : R)
    (e : E) (hi : Bool) (z : WittVector p R) : Prop where
  factor : T.α ∣ (y.block e hi (d.K x T.γ)).det - teichmuller p (dye x y T.t u v e hi) * z
  unit : ∃ w, T.α ∣ z*w - 1

/-- Invariance of the center, including finite level. -/
def Invariant : Prop :=
  ∀ {n : ℕ} {E R : Type} [CommRing R] {x y : Step n E}, y.rank = 1 →
    ∀ {t γ α : R}, t ∣ γ → t ∣ α →
      ∀ (P : x.Edge γ) (Q : y.Edge α) {g g' : Gauge n E R},
        P.dst * g = g' * Q.src → center x y t g = center x y t g'

/-- Local solution, universally evaluable on an open around any
special prime. Shrink the input chart by `f ≠ 0`. -/
def LocalSolve : Prop :=
  ∀ {p n : ℕ} {E R : Type} [CommRing R] [Fact p.Prime] [ZeroCast R p] [PerfectRing R p]
    {x y : Step n E}, x.rank = 1 → y.rank = 1 →
    ∀ {T : Tile p R}, T.Good →
    ∀ {g : Gauge n E (WittVector p R)} {u v}, Chart x y T g u v →
    ∀ (I : Ideal R), I.IsPrime → T.t ∈ I →
    ∃ f ∉ I, ∀ {S : Type} [CommRing S] [ZeroCast S p] [PerfectRing S p]
      (h : R →+* S), IsUnit (h f) → (T.map h).Good →
      ∃ d, Solution x y (T.map h) (Gauge.map (WittVector.map h) g) (h u) (h v) d

/-- Necessity: if exchange exists over a local ring at a special point, the center
ideal is already principal. -/
def Universal : Prop :=
  ∀ {p n : ℕ} {E R : Type} [CommRing R] [IsLocalRing R] [Fact p.Prime] [ZeroCast R p]
    [PerfectRing R p] {x y : Step n E}, y.rank = 1 →
    ∀ {T : Tile p R}, T.Good → ¬ IsUnit T.t →
    ∀ {d : Square n E (WittVector p R)}, d.Valid x y T.γ T.α → ∃ u v, Chart x y T d.g u v

def ExistsPaint : Prop :=
  ∀ {p n : ℕ} {E R : Type} [CommRing R] [Fact p.Prime] [ZeroCast R p] [PerfectRing R p]
    {x y : Step n E}, y.rank = 1 →
    ∀ {T : Tile p R}, T.Good →
    ∀ {d : Square n E (WittVector p R)}, d.Valid x y T.γ T.α →
    ∀ {u v}, Chart x y T d.g u v → ∀ (e : E) (hi : Bool), ∃ z, Paint x y T d u v e hi z

/-- Overlap formula after removing the dye terms. Ticket `r` is the ratio
of dye generators. This holds modulo the tag itself, hence also on special fibers. -/
def CompatiblePaint : Prop :=
  ∀ {p n : ℕ} {E R : Type} [CommRing R] [Fact p.Prime] [ZeroCast R p] [PerfectRing R p]
    {x y : Step n E} {T : Tile p R}, T.Good →
    ∀ {d d' : Square n E (WittVector p R)} {P Q U V},
      d.Valid x y T.γ T.α → d'.Valid x y T.γ T.α →
      d.Coheres d' (x := x) (y := y) (γ := T.γ) (α := T.α) P Q U V →
    ∀ {u v u' v' : R}, T.t = u'*v' →
    ∀ {e : E} {hi : Bool} {z z' r},
      Paint x y T d u v e hi z → Paint x y T d' u' v' e hi z' →
      dye x y T.t u v e hi = r * dye x y T.t u' v' e hi →
      T.α ∣ (y.block e hi (matrix U.src)).det * (teichmuller p r * z) -
        z' * (y.block e hi (matrix Q.src)).det

structure ModelKit : Prop where
  standard {p : ℕ} {R : Type} [CommRing R] [Fact p.Prime] [ZeroCast R p] [PerfectRing R p]
    (q : R) : IsRegular ((p : WittVector p R) - teichmuller p q)
  pairReg {p : ℕ} {R : Type} [CommRing R] [Fact p.Prime] [ZeroCast R p] [PerfectRing R p]
    {T : Tile p R} (good : T.Good) : PairReg T.γ T.α
  invariant : Invariant
  solve : LocalSolve
  universal : Universal
  paint : ExistsPaint
  compatible : CompatiblePaint

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
