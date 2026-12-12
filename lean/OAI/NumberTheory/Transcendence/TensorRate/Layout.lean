module

public import OAI.NumberTheory.Transcendence.Tensor.Layout.Basic

/-!
# Layout dictionary

For reading various statements on tensors, including those in the
preexisting TensorPrice convention. See `ArrayLaws`.

We read “tensor” literally in specified bases. Legs are finite-dimensional,
so based on finite alphabets. Local maps are matrices in specified bases.

* The type X enumerates joint coordinate indices. A layout gives
  equality tests on local indices. One can give the exact alphabet
  presentation (`Frame`); this also lets one disambiguate on empty
  tensor formats, where individual alphabets might not be determined.
* A local matrix can be read directly on X: giving just what's used,
  namely entries at local indices of joint indices. The condition
  is `Layout.At`.
* `Factors`: a family of such matrices, or similarly a family
  of local factors of a tensor. See also `Layout.Pure`.

Builds on tensor library (`OAI.NumberTheory.Transcendence/Tensor/Layout` etc.).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate

open Tensor

variable {S X Y K : Type}

structure Factors (K : Type) (L : Layout S X) where
  entry : S → X → K
  at_leg (s : S) : L.At s (entry s)

variable {L : Layout S X} {M : Layout S Y}

/-- Their product. -/
def Factors.val [Fintype S] [CommMonoid K] (f : Factors K L) (x : X) : K :=
  ∏ s, f.entry s x

def Factors.map {K' : Type} (f : Factors K L) (g : K → K') : Factors K' L where
  entry s x := g (f.entry s x)
  at_leg s := (f.at_leg s).then_apply g

/-- One matrix per site. -/
abbrev LegMaps (K : Type) (L : Layout S X) (M : Layout S Y) :=
  Factors K (L.prod M)

/-- Applying matrices: restriction X→Y. -/
def send [Fintype S] [Fintype X] [CommSemiring K]
    (f : LegMaps K L M) (t : X → K) (y : Y) :=
  ∑ x, t x * f.val (x,y)

/-- Giving the coordinate presentation. -/
def Frame (L : Layout S X) {A : S → Type} (e : X → ∀ s, A s) : Prop :=
  Function.Bijective e ∧ ∀ s x x', L.rel s x x' ↔ e x s = e x' s

/-- One leg at each site. -/
abbrev cart (A : S → Type) := Layout.pi (fun s => Layout.atom s (A s))

class ArrayLaws : Prop where
  cartesian {S : Type} (A : S → Type) : Frame (cart A) id

  available {S X : Type} [Nonempty S] [Finite X] (L : Layout S X) :
    ∃ (A : S → Type) (e : X → ∀ s, A s), (∀ s, Finite (A s)) ∧ Frame L e

  product {S X Y : Type} {L : Layout S X} {M : Layout S Y}
    {A B : S → Type} {e : X → ∀ s, A s} {f : Y → ∀ s, B s} :
    Frame L e → Frame M f → Frame (L.prod M) (fun i s => (e i.1 s, f i.2 s))

  pi {S I : Type} {X : I → Type} {A : I → S → Type}
    {L : ∀ i, Layout S (X i)} {e : ∀ i, X i → ∀ s, A i s}
    (he : ∀ i, Frame (L i) (e i)) :
    Frame (Layout.pi L) (fun x s i => e i (x i) s)

  group {S T X : Type} {L : Layout S X} {A : S → Type} {e : X → ∀ s, A s}
    (he : Frame L e) (f : S → T) :
    Frame (L.map f) (fun x t (s : {s // f s = t}) => e x s.val)

  /-- Relabeling, when the alphabets are determined. -/
  relabel {S X Y : Type} [Nonempty X] {L : Layout S X} {M : Layout S Y}
    {A B : S → Type} {e : X → ∀ s, A s} {f : Y → ∀ s, B s}
    (he : Frame L e) (hf : Frame M f) (g : X ≃ Y) :
    L.Local M g ↔ ∀ s, ∃ h : A s ≃ B s, ∀ x, h (e x s) = f (g x) s

  /-- Local factors = matrices (or vectors).
  Can even control a predicate on all entries (including over empty joint formats). -/
  entry {S X K : Type} {L : Layout S X} {A : S → Type} {e : X → ∀ s, A s}
    (he : Frame L e) (z : K) (s : S) (P : K → Prop) (hz : P z)
    (u : X → K) :
    L.At s u ∧ (∀ x, P (u x)) ↔
      ∃ v : A s → K, (∀ i, P (v i)) ∧ ∀ x, u x = v (e x s)
  from_leg {S X K : Type} {L : Layout S X} {A : S → Type} {e : X → ∀ s, A s}
    (he : Frame L e) (s : S) (v : A s → K) : L.At s (fun x => v (e x s))

  pure {S X K : Type} [Fintype S] [Nonempty S] [CommMonoid K]
    (L : Layout S X) (t : X → K) :
    L.Pure t ↔ ∃ f : Factors K L, t = f.val

  res {S X Y K : Type} [Fintype S] [Nonempty S] [Fintype X] [CommSemiring K]
    (L : Layout S X) (M : Layout S Y) (t : X → K) (u : Y → K) :
    L.Res t M u ↔ ∃ f : LegMaps K L M, u = send f t

  /-- Support = nontrivial sites, when alphabets are determined. -/
  supp {S X : Type} [Nonempty X] {L : Layout S X}
    {A : S → Type} {e : X → ∀ s, A s}
    (he : Frame L e) (s : S) :
    s ∈ L.supp ↔ Nontrivial (A s)
  finite {S X : Type} [Finite X] (L : Layout S X) : L.supp.Finite

  /-- Crossing to specified site subset; map back to insert unit legs. -/
  onSet {S X : Type} (L : Layout S X) (D : Set S) (hd : D.Nonempty)
    (h : L.supp ⊆ D) :
    ∃ L' : Layout D X, L = L'.map Subtype.val

  pure_map {S T X K : Type} [Nonempty S] [CommMonoid K] {f : S → T}
    (hf : Function.Injective f) (L : Layout S X) (t : X → K) :
    (L.map f).Pure t ↔ L.Pure t

  res_map {S T X Y K : Type} [Nonempty S] [CommSemiring K] {f : S → T}
    (hf : Function.Injective f)
    (L : Layout S X) (M : Layout S Y) (t : X → K) (u : Y → K) :
    (L.map f).Res t (M.map f) u ↔ L.Res t M u

end OAI.NumberTheory.Transcendence.TensorRate
