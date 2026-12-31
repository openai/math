module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Traffic

/-!
# Comparisons of jets at a cut: statement

MS07 wild-contact, local interpolation context for collision (two:a:ordinary;
two:a:interpolation(ii), late representation for (iii)). Also both orientations
and powers of Frobenius. Use at hubs together with Traffic and Sheets.

Slope = minus log radius. Lengths raw local; divide by d = [K:ℚ] for MS.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

open Real Packet Thick

variable {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
  {A : Source s Ω D}

namespace Compare

/-- Ordinary case for (earlier band E, later F).
E is obtained by positive iterations of
`(radius, g) ↦ (p·radius, σ·g)` on F; earlier means lower slopes. -/
def Pair (r : Request K P) (v : FinPlace P) (E F : Band K.G) : Prop :=
  (r.phase v).e = 1 ∧ E.span ≤ (r.phase v).L ∧
  ∃ n : ℕ, 0 < n ∧ E = F.shift (-(n * (r.phase v).L))
    (Equiv.mulLeft ((r.basePlace v).arFrob ℚ) ^ n)

/-- Budget b (order; folded order for stacks). -/
def Allows (r : Request K P) (v : FinPlace P) (D : ℝ) (ν : Digits) (b : ℝ) : Prop :=
  b * logPrime r.anchor ≤ D ∧ b * paperA r v ≤ rest D ν

/-- Canonical sheet profile of width a at slopes starting at l. -/
def period (r : Request K P) (v : FinPlace P) (a l : ℝ) : StepProfile K.G :=
  (Band.Ico l (l + (r.phase v).L)).profile (a / (r.phase v).L)

variable (C : Chart A) (v : FinPlace P)

structure Cross : Prop where
  /-- Ordinary forward comparisons at depth ⩽ order difference × minimum price. -/
  forward {ν} (fit : FitsCut D ν) {E F} (pair : Pair r v E F) {i j}
      (hi : 0 ≤ i) (hij : i ≤ j) (allow : Allows r v D ν j)
      {l u} (lu : l ≤ u) (shallow : u - l ≤ (j - i) * (exp E.left * (r.phase v).L)) :
    jet C v ν E i l u ≤ jet C v ν F j l u ∧
    jet C v ν F i l u ≤ jet C v ν E j l u
  /-- Ordinary reverse comparisons, losing k in order. Push uses the
  canonical inclusion of the bottom subwindow [l,t] into [l,u]. -/
  reverse {ν} (fit : FitsCut D ν) {E F} (pair : Pair r v E F) {i j k}
      (hk : 0 ≤ k) (hi : k ≤ i) (hj : k ≤ j) (allow : Allows r v D ν (i + j - k))
      {l t u} (bottom : l ≤ t) (tu : t ≤ u)
      (shallow : t - l ≤ (i - k) * (exp E.left * (r.phase v).L))
      (deep : (i + j - k) * (exp E.right * (r.phase v).L) ≤ u - l) :
    let p := (A.ar.win v (C.row ν)).ch l t l u
    p.push (jet C v ν E j l t) ≤ jet C v ν F i l u ⊔ jet C v ν E (j - k) l u ∧
    p.push (jet C v ν F j l t) ≤ jet C v ν E i l u ⊔ jet C v ν F (j - k) l u
  /-- Comparison of stacks over the same arc. For a fraction 1−ξ use
  i giving X.total i = (1−ξ)b where b = Y.total j.
  Works for arbitrary finite positions; also use with one position
  going to late slopes on the arc (subdivide using Sheets). -/
  arc {ν} (fit : FitsCut D ν) {X Y : Stack K.G} {n}
      (hx : X.Valid (r.phase v) (r.phase v).L) (hy : Y.Valid (r.phase v) (r.phase v).L)
      (shift : X.Shift (r.phase v) n Y)
      {i j} (hi : 0 ≤ i) (hj : 0 ≤ j) (le : X.total i ≤ Y.total j)
      (allow : Allows r v D ν (Y.total j))
      {l u} (lu : l ≤ u)
      (depth : u - l ≤ (Y.total j - X.total i) * paperA r v * exp (min X.l Y.l)) :
    jet C v ν X.band i l u ≤ jet C v ν Y.band j l u

/-- Late representation by full profiles. Use Sheets.pieces to write
image as jet sum for constituents on disjoint phases. Late here means
limit *within* the local category as slopes go to +∞. Quantitative estimate;
dist = rank distance (length of join − length of intersection). -/
structure Late : Prop where
  exists_full {a} (ha : 0 ≤ a)
      (anchor : (a / (r.phase v).L) * logPrime r.anchor ≤ D) (l : ℝ) :
    let x := period r v a l
    x.Above l ∧ (r.phase v).Full (a / paperA r v) x ∧ Admit r D x
  late {ν} (fit : FitsCut D ν) {a} (ha : 0 ≤ a) (room : a ≤ rest D ν)
      {x} (hx : Admit r D x) (full : (r.phase v).Full (a / paperA r v) x)
      {slope} (above : x.Above slope) {l u} (lu : l ≤ u) :
    let d : ℝ := K.d
    let h := u - l
    let y := image C v ν x l u
    let f b := A.ar.sp v (C.digit ν v.p b) l u
    (r.phase v).cost x = a ∧ rk y = h * (d * a) ∧ rk (f a) = rk y ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, h ≤ (1-t) * (a * exp slope) →
        image C v ν (x.scale t) l u ≤ f a ∧ f (t*a) ≤ y) ∧
    dist y (f a) ≤ 2 * h^2 * d * exp (-slope)

structure Laws : Prop extends Cross C v, Late C v

end Compare

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm
