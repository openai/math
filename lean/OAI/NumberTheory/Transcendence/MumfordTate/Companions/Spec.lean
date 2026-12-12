module

public import OAI.NumberTheory.Transcendence.MumfordTate.Companions.Defs
public import OAI.NumberTheory.Transcendence.Arith.Local.Action
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import OAI.NumberTheory.Transcendence.Groups.Representation.Defs

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Companions

open Matrix Groups
open Function (Injective Surjective Bijective)

variable {K k : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

open Arith.Local Filter

variable {p : Nat.Primes}

def Unram (r : Fam (GK K) n) (ι : qbar →+* PadicAlgCl p) : Prop :=
  ∀ g ∈ inertia p, ∀ σ : GK K, (∀ x, ι (σ.val x) = g (ι x)) → r σ = 1

def Fam.Weight (U : Fam (Tag K) n) (w : ℤ) : Prop :=
  ∀ z : ℂˣ, U (.hod (z, z)) = (z ^ w) • 1

def Fam.Weil (U : Fam (Tag K) n) (w : ℤ) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* PadicAlgCl p, ∀ g, IsGeoFrobK K ι g →
    ∀ ℓ, ℓ ≠ p → ∀ j : Idn ℓ, ∀ α, (U.realize j g).val.charpoly.IsRoot α →
      α ∈ qbar ∧ ∀ τ : GalC, ‖τ α‖ ^ 2 = (resCard K ι : ℝ) ^ w

structure SimpleCorrespondence (geo gen : Pred K) (j : Idn p) : Prop where
  origin {n : FI} {U : Fam (Tag K) n} (hu : Obj geo qbar U) :
    Origin gen j (U.realize j)
  simple {n : FI} {U : Fam (Tag K) n} (hu : Obj geo qbar U) :
    (U.realize j).Simple ⊤ ↔ U.Simple qbar
  semisimple {n : FI} {U : Fam (Tag K) n} (hu : Obj geo qbar U) :
    (U.realize j).Semisimple ⊤ ↔ U.Semisimple qbar
  injective {n m : FI} {U : Fam (Tag K) n} {V : Fam (Tag K) m}
      (hu : Obj geo qbar U) (hv : Obj geo qbar V) :
    (U.realize j).Iso ⊤ (V.realize j) ↔ U.Iso qbar V
  surjective {n : FI} {r : Fam (GK K) n} (hr : Origin gen j r)
      (hs : r.Simple ⊤) :
    ∃ U : Fam (Tag K) n, Obj geo qbar U ∧ U.Simple qbar ∧ r.Iso ⊤ (U.realize j)
  series {n : FI} {U : Fam (Tag K) n} (hu : Obj geo qbar U) (d S) :
    U.Series qbar d S → (U.realize j).Series ⊤ d S

/-- Companions theorem (excluding number field coefficients part).
`proj w` specifies Tate twists of single smooth projective
cohomologies of the indicated weight after twist. -/
structure SimpleConclusions (geo gen : Pred K) (proj : ℤ → Pred K) : Prop where
  unram {n : FI} {U : Fam (Tag K) n} (hu : Obj geo qbar U) :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∀ ℓ, ℓ ≠ p → ∀ j : Idn ℓ, ∀ ι : qbar →+* PadicAlgCl p, Unram (U.realize j) ι
  exists_series {n : FI} (U : Fam (Tag K) n) : ∃ d S, U.Series qbar d S
  pure {n : FI} {U : Fam (Tag K) n} (hu : Obj geo qbar U)
      (hs : U.Simple qbar) :
    ∃ w, U.Weight w ∧ U.Weil w ∧
      ∃ (m : FI) (Y : Sys K m), geo Y ∧ proj w Y ∧ U.SplitIn qbar (tags Y)
  correspondence {ℓ} (j : Idn ℓ) : SimpleCorrespondence geo gen j

/-! ## Parameters -/

def red (geo : Pred K) : Pred K :=
  fun _ _ _ X => geo X ∧ Reductive X.group

/-- Reductive stages realize the maximal pro-reductive quotient:
i.e., all stages reductive and a parameter factors through them
iff its algebraic image group is reductive. -/
structure RedAdequacy (geo : Pred K) : Prop where
  pro : ProAdequacy (red geo)
  factors {k : _} {n : FI} (U : Fam (Tag K) n) :
    Obj (red geo) k U ↔ Obj geo k U ∧ Reductive U.hull

variable {I : Type}

/-- Linear algebraic group over qbar, no reductivity assumption needed. -/
structure Target (L : Subgroup (GL n ℂ)) : Prop where
  closed : ZClosed (L : Set (GL n ℂ))
  defined : DefinedOver qbar (L : Set (GL n ℂ))

def Fam.Lands (U : Fam I n) (L : Subgroup (GL n ℂ)) : Prop :=
  ∀ i, U i ∈ L

def Fam.Lands.along {U : Fam I n} {L : Subgroup (GL n ℂ)}
    (h : U.Lands L) (f : L →* GL m ℂ) : Fam I m :=
  fun i => f ⟨U i, h i⟩

def Fam.conj (U : Fam I n) (g : GL n ℂ) : Fam I n :=
  fun i => g * U i * g⁻¹

/-- Equivalence relation for parameter classes. -/
def Related (k : IntermediateField ℚ ℂ) (L : Subgroup (GL n ℂ))
    (U V : Fam I n) : Prop :=
  ∃ g ∈ zIdentityComponent L, IsRationalPoint k g ∧ U.conj g = V

/-- Parameter on the maximal pro-reductive quotient. -/
structure Global (geo : Pred K) (L : Subgroup (GL n ℂ)) (U : Fam (Tag K) n) : Prop where
  obj : Obj (red geo) qbar U
  lands : U.Lands L

/-- Semisimple parameter of geometric origin. -/
structure LocalParam (gen : Pred K) (j : Idn p) (L : Subgroup (GL n ℂ))
    (r : Fam (GK K) n) : Prop where
  origin : Origin gen j r
  lands : r.Lands L
  semisimple : Reductive r.hull

/-- Bijection and independence of "geometric origin". -/
structure ParameterCorrespondence (geo gen : Pred K) (j : Idn p)
    (L : Subgroup (GL n ℂ)) : Prop where
  restriction {U} (h : Global geo L U) : LocalParam gen j L (U.realize j)
  injective {U V} (h : Global geo L U) (h' : Global geo L V) :
    Related ⊤ L (U.realize j) (V.realize j) ↔ Related qbar L U V
  surjective {r} (h : LocalParam gen j L r) :
    ∃ U, Global geo L U ∧ Related ⊤ L (U.realize j) r
  geometric {m : FI} (f : L →* GL m ℂ) (hf : Regular f) (hi : Injective f)
      {r : Fam (GK K) n} (h : r.Lands L) :
    Origin gen j (h.along f) ↔ Origin gen j r
  global_conj {U V} (h : Global geo L U) :
    Related qbar L U V → Global geo L V
  local_conj {r s} (h : LocalParam gen j L r) :
    Related ⊤ L r s → LocalParam gen j L s

/-- Γ identifies the pro-component group: component maps hit every
component, locally constant and kernels cofinal. Also component
evaluation compatibility: on restriction or any corresponding local
parameter, evaluation on a Γ element yields the component prescribed
by the global parameter. We express this in terms of the tag of
that Γ element (using *any* Idn); for regular finite projections,
it suffices of course to state for the component in the target. -/
structure ComponentConclusions (geo : Pred K) : Prop where
  independent {n : FI} {X : Sys K n} (hx : geo X)
      {p q : Nat.Primes} (j : Idn p) (j' : Idn q) (g) :
    ((tags X).realize j g)⁻¹ * (tags X).realize j' g ∈ zIdentityComponent X.group
  hits {n : FI} {X : Sys K n} (hx : geo X) {p : Nat.Primes} (j : Idn p)
      {x} (h : x ∈ X.group) :
    ∃ g, ((tags X).realize j g)⁻¹ * x ∈ zIdentityComponent X.group
  kernel {n : FI} {X : Sys K n} (hx : geo X) :
    ∃ E : IntermediateField ℚ ℂ, NumberField E ∧
      ∀ {p} (j : Idn p) (g : GK K), g.val ∈ GK E →
        (tags X).realize j g ∈ zIdentityComponent X.group
  cofinal (E : IntermediateField ℚ ℂ) [NumberField E] :
    ∃ (n : FI) (X : Sys K n), red geo X ∧
      ∀ {p} (j : Idn p) (g : GK K),
        (tags X).realize j g ∈ zIdentityComponent X.group → g.val ∈ GK E
  compatible {n : FI} {L : Subgroup (GL n ℂ)} (hL : Target L)
      {U} (h : Global geo L U) {p q : Nat.Primes} (j : Idn p) (j' : Idn q)
      {r} (hr : Related ⊤ L (U.realize j) r) (g) :
    (U.realize j' g)⁻¹ * r g ∈ zIdentityComponent L

/-- Binary product in GL. -/
def prodTarget (L : Subgroup (GL n ℂ)) (M : Subgroup (GL m ℂ)) : Subgroup (GL (n ⊕ m) ℂ) :=
  (L.prod M).map glSum

/-- Compatibility with products under block sum, which commutes
definitionally with realization. -/
structure ProductConclusions (geo gen : Pred K)
    (L : Subgroup (GL n ℂ)) (M : Subgroup (GL m ℂ)) : Prop where
  target : Target (prodTarget L M)
  lands {I : Type} (W : Fam I (n ⊕ m)) :
    W.Lands (prodTarget L M) → ∃ U V, Fam.sum U V = W
  global_iff (U V) :
    Global geo (prodTarget L M) (Fam.sum U V) ↔
      Global geo L U ∧ Global geo M V
  local_iff {p : Nat.Primes} (j : Idn p) (r s) :
    LocalParam gen j (prodTarget L M) (Fam.sum r s) ↔
      LocalParam gen j L r ∧ LocalParam gen j M s
  related_iff {I : Type} {k : _} (U U' : Fam I n) (V V' : Fam I m) :
    Related k (prodTarget L M) (U.sum V) (U'.sum V') ↔
      Related k L U U' ∧ Related k M V V'

variable {ι : Type}

/-- Joint algebraic monodromy of a family. -/
structure JointConclusion (geo : Pred K) (j : Idn p)
    {d : ι → FI} (U : ∀ i, Fam (Tag K) (d i)) : Prop where
  simultaneous :
    ∃ (n : FI) (X : Sys K n), red geo X ∧ ∀ i, ∃ f, Presents qbar X (U i) f
  closure {n : FI} {X : Sys K n} (hx : geo X)
      (f : ∀ i, X.group →* GL (d i) ℂ) (hf : ∀ i, Presents qbar X (U i) (f i))
      (c : ∀ i, GL (d i) ℂ) :
    zClosure (Set.range (fun g i => ((U i).realize j).conj (c i) g)) =
      Set.range (fun x i => c i * f i x * (c i)⁻¹)

/-- Parameter theorem (for any linear algebraic target). -/
structure ParameterConclusions (geo gen : Pred K) : Prop where
  redAdequacy : RedAdequacy geo
  equivalence {I : Type} {k : _} {n : FI} (L : Subgroup (GL n ℂ)) :
    Equivalence (α := Fam I n) (Related k L)
  correspondence {p : Nat.Primes} (j : Idn p) {n : FI} {L : Subgroup (GL n ℂ)} :
    Target L → ParameterCorrespondence geo gen j L
  components : ComponentConclusions geo
  products {n m : FI} {L : Subgroup (GL n ℂ)} {M : Subgroup (GL m ℂ)} :
    Target L → Target M → ProductConclusions geo gen L M
  joint {p : Nat.Primes} (j : Idn p) {ι : Type} [Finite ι]
      {d : ι → FI} (U : ∀ i, Fam (Tag K) (d i)) :
    (∀ i, Obj (red geo) qbar (U i)) → JointConclusion geo j U

end OAI.NumberTheory.Transcendence.MumfordTate.Companions
