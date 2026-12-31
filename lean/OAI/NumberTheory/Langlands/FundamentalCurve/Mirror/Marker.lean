module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tape
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Space
public import OAI.NumberTheory.Langlands.ED.Code.Matching

/-!
# Marker interpolation

From a system of high-width interpolation tapes in many directions
derive compatible theta coordinates. Surface compatibility needed
pairwise, just once per ordered pair.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED ED.Torsion ED.Code
open scoped Ac Space Matrix

namespace Marker

variable [Division] [TorsionData] [Phases]
variable {C : Ac.{0}} [Abel C] [Space C] {X : C} {n : Type}

abbrev Range (n : Type) := (n → ℤ) → ℤ → Prop
abbrev Curves (n : Type) (X : C) := (n → ℤ) → ℤ → P → Tape P X

/-- Interpolation is perfect in degree d. -/
def Perfect (A : Tape P X) (d : ℤ) : Prop :=
  ∀ {J : Type} [Fintype J] (t : J → P), d = Fintype.card J →
    Function.Injective (red ∘ t) →
    Function.Bijective (fun x j => A.val (t j) x)

/-- High-width interpolation laws. -/
structure High (W : Range n) (A : Curves n X) : Prop where
  exists_width (p) (hp : p ≠ 0) : ∃ d, W p d
  pos {p d} (hp : p ≠ 0) : W p d → 0 < d
  step {p d} (hp : p ≠ 0) : W p d → W p (d+1)
  perfect {p d} (hp : p ≠ 0) (h : W p d) (u) : Perfect (A p d u) d
  deck {p d u} (hp : p ≠ 0) (h : W p d) {f} (hf : f ∈ A p d u)
    (s) {l} (hl : Period l) : f (s+l) = multiplier d u l s • f s
  translate {p d u} (hp : p ≠ 0) (h : W p d) {f} (hf : f ∈ A p d u) (a) :
    (fun s => f (s+a)) ∈ A p d (u+d*a)
  period {p d u} (hp : p ≠ 0) (h : W p d) {f} (hf : f ∈ A p d u) {l} (hl : Period l) :
    (fun s => phase l s • f s) ∈ A p d (u+l)
  negate {p d u} (hp : p ≠ 0) (h : W p d) (h' : W (-p) d) {f} (hf : f ∈ A p d u) :
    (fun s => f (-s)) ∈ A (-p) d (-u)
  mul {p d u} (hp : p ≠ 0) (h : W p d) {f} (hf : f ∈ A p d u) (a) :
    (fun s => thetaFn (s+a) • f s) ∈ A p (d+1) (u+a)

/-- Curve condition, degenerating at zero to ordinary scalar coding. -/
structure Line (A : Curves n X) (p : n → ℤ) (d : ℤ) (u : P) (f : P → El X) : Prop where
  mem (hp : p ≠ 0) : f ∈ A p d u
  scalar (hp : p = 0) (l : El X →ₗ[K0] K0) :
    (fun s => l (f s)) ∈ code d u

abbrev Square := Fin 2 → P

/-- Surface interpolation needed for a pair. -/
structure Surface (A : Curves n X) (p q) (d e) (S : Tape Square X) : Prop where
  row {f} (hf : f ∈ S) (t) : (fun s => f ![s,t]) ∈ A p d 0
  col {f} (hf : f ∈ S) (s) : (fun t => f ![s,t]) ∈ A q e 0
  diag {f} (hf : f ∈ S) (a b) :
    Line A (p+q) (d+e) (d*a+e*b) (fun s => f ![s+a,s+b])
  grid {I J : Type} [Fintype I] [Fintype J] {s : I → P} {t : J → P}
    (hd : d = Fintype.card I) (he : e = Fintype.card J)
    (hs : Function.Injective (red ∘ s)) (ht : Function.Injective (red ∘ t)) :
    Function.Bijective (fun x (i : I × J) => S.val ![s i.1,t i.2] x)

def Full (W : Range n) (A : Curves n X) : Prop :=
  ∀ p q, p ≠ 0 → q ≠ 0 → ∃ d e, W p d ∧ W q e ∧
    (p+q ≠ 0 → W (p+q) (d+e)) ∧ ∃ S, Surface A p q d e S

abbrev Frames (n : Type) (X : C) := (n → ℤ) → P → Mor X X

/-- Coordinates fitting all curve tapes at the valid widths. -/
structure Fits (W : Range n) (A : Curves n X) (F : Frames n X) : Prop where
  coordinates : Coordinates F
  iso {p} (hp : p ≠ 0) (s) : (F p s).IsIso
  mem {p d} (hp : p ≠ 0) (h : W p d) {u a g} (hg : g ∈ code (d-1) (u-a)) (x) :
    (fun s => g s • F p (s+a) x) ∈ A p d u

class Law : Prop where
  fit {C : Ac.{0}} [Abel C] [Space C] {X : C} {n : Type} {W : Range n} {A : Curves n X}
    (h : High W A) (s : Full W A) :
    ∃ F, Fits W A F

omit [Division] [TorsionData] [Phases] in
lemma tape_smul {I : Type} (a : Tape I X) (c : K0) {f} (hf : f ∈ a) : c • f ∈ a := by
  rcases hf with ⟨x,rfl⟩
  exact ⟨c • x,funext fun _ => Space.map_smul ..⟩

omit [Division] [TorsionData] [Phases] [Space C] in
lemma Perfect.ext {J : Type} [Fintype J] {d} {a : Tape P X} (h : Perfect a d)
    {t : J → P} (hd : d = Fintype.card J) (ht : Function.Injective (red ∘ t))
    {f g} (hf : f ∈ a) (hg : g ∈ a) (he : ∀ i, f (t i) = g (t i)) : f = g := by
  rcases hf with ⟨x,rfl⟩
  rcases hg with ⟨y,rfl⟩
  have : x = y := (h t hd ht).1 (funext he)
  rw [this]

omit [Division] [TorsionData] [Phases] [Space C] in
lemma lift_iso {Y : C} {I : Type} [Finite I] (f : I → Mor Y X) :
    (bipro.lift f).IsIso ↔ Function.Bijective (fun x i => f i x) := by
  rw [Mor.isIso_iff]
  let e := (bipro.elEquiv fun _ : I => X).symm
  have : (bipro.lift f).act = e ∘ (fun x i => f i x) := funext fun _ => bipro.lift_apply ..
  change Function.Bijective (bipro.lift f).act ↔ _
  rw [this,e.bijective.of_comp_iff']

end Marker

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
