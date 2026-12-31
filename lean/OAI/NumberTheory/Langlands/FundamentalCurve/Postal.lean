module

public import OAI.MeasureTheory.Langlands.MapOrZero
public import OAI.NumberTheory.Langlands.SliceHaar
public import OAI.NumberTheory.Langlands.FundamentalCurve.FieldWaveContact.FieldWave
public import OAI.NumberTheory.Langlands.MotionArtin
public import OAI.NumberTheory.Langlands.Displacement
public import OAI.NumberTheory.Langlands.MotionMeasure
public import OAI.NumberTheory.Langlands.FinPlace.Relative
public import OAI.NumberTheory.Langlands.PlacesRational

/-! Exact prime measures target, complementing the distributional and
local targets in `HaveSlice.SliceHave` etc. Group variable K will be that of a tower,
with wave data. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Postal

open MeasureTheory.Langlands

open _root_.MeasureTheory TimeGroup _root_.Filter _root_.Topology Set
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    (f : K →ₜ* G)
    {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

/-- All primes refer to straight projection `f`. -/
def Good (p : Nat.Primes) : Prop :=
  goodPrime K (FinPlace.ratEquiv.symm p) {k | f k = 1}

/-- Level carries the Galois group of a Galois overfield, in particular
of the normal closure. -/
def Carries (F : Type) [Field F] [NumberField F] : Prop :=
  ∃ (E : GField), Nonempty (F →+* E) ∧
    f.toMonoidHom.ker ≤ (GalCompact.artin K E).toMonoidHom.ker

/-- Prime motion read at a point (good prime). -/
def motion (x : PlacePt K) : G := f x.displacement

/-- Image G_F of K_F at the level. -/
def region : Set G := f '' (KF K ι : Set K)

def classOf (g : G) : Set G :=
  range (fun k : KF K ι => f k * g * (f k)⁻¹)

def classLaw (g : G) : Measure G :=
  mapOrZero (fun k : KF K ι => f k.1 * g * (f k.1)⁻¹) (haarProb (KF K ι))

variable (K) in
/-- Conditional point measure at v. -/
def conditioned (v : FinPlace F) : Measure (PlacePt K) :=
  let S := placeFiber K ι v
  (placeMeasure K S)⁻¹ • (placeMeasure K).restrict S

/-- Law of motion^j given v. -/
def post (v : FinPlace F) (j : ℕ+) : Measure G :=
  mapOrZero (fun x => motion f x ^ (j:ℕ)) (conditioned K ι v)

/-- Good-prime slice assertions. -/
structure Service : Prop where
  cofinite : ∀ᶠ p in cofinite, Good f p
  motion_cont {p} (hg : Good f p) :
    ContinuousOn (motion f) (placeFiber K (.id ℚ) (FinPlace.ratEquiv.symm p))
  cond_prob (v : FinPlace F) : IsProbabilityMeasure (conditioned K ι v)
  post_prob {v : FinPlace F} (hg : Good f v.p) (j) :
    IsProbabilityMeasure (post f ι v j)
  single_class {v : FinPlace F} (hg : Good f v.p) (j) (x) (hx : x ∈ placeFiber K ι v) :
    post f ι v j = classLaw f ι (motion f x ^ (j:ℕ))
  unram (hc : Carries f F) (v : FinPlace F) (hg : Good f v.p) : v.ramIdx ℚ = 1
  degree_one (hc : Carries f F) (v : FinPlace F) (hg : Good f v.p)
      (x) (hx : x ∈ placeFiber K ι v) :
    motion f x ∈ region f ι ↔ v.q = v.p.val
  class_support (g) : (classLaw f ι g).support = classOf f ι g
  in_region (p : Nat.Primes × ℕ+) (hg : Good f p.1)
      (r) (hr : r ∈ powersOver F p) : (post f ι r.1 p.2).support ⊆ region f ι

def simple : Set (FinPlace F) := {v | Good f v.p ∧ v.q = v.p.val}

def cost (w : ℝ × G → ℂ) (N : ℝ) (v : simple f (F := F)) : ℂ :=
  (Real.log v.1.q / v.1.q) • ∫ g, w (Real.log v.1.q - N, g) ∂post f ι v 1

structure Horizon : Prop where
  finite {w : ℝ × G → ℂ} (hc : HasCompactSupport w) (N) :
    (Function.support (cost f ι w N)).Finite
  tendsto {w : ℝ × G → ℂ} (hc : HasCompactSupport w) (hw : Continuous w) :
    Tendsto (fun N => ∑' v, cost f ι w N v) atTop
      (𝓝 (∫ z : ZF K ι, w (z.1.toAdd,f z.2) ∂kappa (KF K ι)))

variable [HasContact K] [Wave K]

variable {ι} in
def part {v : FinPlace F} (P : Prolong K ι v) (j : ℕ+) : Measure (ZF K ι) :=
  conjAvg ((P.primeSlice j).map Subtype.val)

structure Parts : Prop where
  choices (v : Place F) : Nonempty (Prolong K ι v)
  probability {v : FinPlace F} (P : Prolong K ι v) (j) :
    IsProbabilityMeasure (part P j)
  support {v : FinPlace F} (P : Prolong K ι v) (j) :
    (part P j).support = placeSlice K ι v (primeTimeK (v,j))
  disjoint {v w : FinPlace F} {t : ℝ} (ht : 0 < t) (h : v ≠ w) :
    Disjoint ((ZF.gal K ι) '' placeSlice K ι v t) ((ZF.gal K ι) '' placeSlice K ι w t)
  decomposition (P : ∀ v : Place F, Prolong K ι v) (p) :
    (Wave.omegaSub (KF K ι)).restrict {z | z.1.toAdd = primeTime p} =
      ∑ r ∈ powersOver F p, ENNReal.ofReal (primeWeightK r) • part (P r.1) r.2
  galois [MeasurableSpace (AbsGal F)] [BorelSpace (AbsGal F)]
      {v : FinPlace F} (P : Prolong K ι v) (j) :
    (part P j).map (ZF.gal K ι) =
      ((WeilDegree.degHaar (LocalWeil v.Comp) (j:ℕ)).prod (haarProb (KF K ι))).map
        (fun a => KF.gal K ι a.2 * P.loc.galMap (LocalWeil.toGalois _ a.1) * (KF.gal K ι a.2)⁻¹)

structure Projects : Prop where
  post_eq (p : Nat.Primes × ℕ+) (hg : Good f p.1)
      (r) (hr : r ∈ powersOver F p) (P : Prolong K ι r.1) :
    post f ι r.1 p.2 = mapOrZero (fun z => f z.2) (part P r.2)

variable (K)

/-- Exact global sorting of prime-positive mass, plus projections
and horizon for every compact Lie level. -/
class Laws : Prop where
  parts {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) :
    Parts (K := K) ι
  level {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [IsCompactLie G] (f : K →ₜ* G) :
    Service f ι ∧ Horizon f ι ∧ Projects f ι

end OAI.NumberTheory.Langlands.FundamentalCurve.Postal
