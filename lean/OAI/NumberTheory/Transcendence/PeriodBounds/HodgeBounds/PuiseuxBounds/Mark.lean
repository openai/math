module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Band
public import OAI.NumberTheory.Transcendence.AffineSol
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Statement: Extension of a marking

For *Arithmetic estimates* Lemma H.13 and the analogous lemma in *p-adic Schanuel*.

Direct conventions with finite étale algebras.
We prove more generally extension for maps from a second torsor.
Thus, besides the case in the drafts, also for isomorphism
expressed by an equivariant map directly from the root torsor,
with *any* homomorphism (interpretation discussed with the result).

Torsor syntax corresponding to MarkedSystems.Torsor and MarkedSystems.TorsorMap,
modified.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds

open Function

/-- Finite étale torsor. We give the action on the *algebra*
as a left action; so solutions have a right action. -/
structure Weft (R G : Type) [CommRing R] [Group G] where
  A : Type
  [ring : CommRing A]
  [alg : Algebra R A]
  [etale : Algebra.Etale R A]
  [finite : Module.Finite R A]
  act : G →* (A ≃ₐ[R] A)
  nonempty {L : Type} [Field L] [IsAlgClosed L] (j : R →+* L) :
    Nonempty (Sol j A)
  regular {L : Type} [Field L] [IsAlgClosed L] {j : R →+* L}
    (s : Sol j A) : Bijective (fun g => s.comp (act g).toAlgHom)

attribute [instance] Weft.ring Weft.alg Weft.etale Weft.finite

variable {R S G H : Type} [CommRing R] [CommRing S] [Group G] [Group H]

instance : CoeSort (Weft R G) Type := ⟨Weft.A⟩

/-- Equivariant map, written on algebras. -/
@[ext]
structure Shuttle (π : H →* G) (D : Weft R H) (T : Weft R G) where
  hom : T →ₐ[R] D
  act (g : H) (x) : D.act g (hom x) = hom (T.act (π g) x)

/-- Equivariant base change. UP for every scalar specialization. -/
structure Stitch (f : R →+* S) (D : Weft R G) (E : Weft S G) where
  hom : D →+* E
  base (r : R) : hom (algebraMap R _ r) = algebraMap S _ (f r)
  act (g : G) (x) : E.act g (hom x) = hom (D.act g x)
  univ {L : Type} [CommRing L] (j : S →+* L) (s : Sol (j.comp f) D) :
    ∃! t : Sol j E, ∀ x, t (hom x) = s x

abbrev Strip (K : Type) [NontriviallyNormedField K] (a : ℝ) :=
  {U : Band K // U.hi < a}

/-- Finite étale torsor on the punctured disk `0 < ‖x‖ < a`. -/
structure Cloth (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (a : ℝ) (G : Type) [Group G] where
  obj (U : Strip K a) : Weft U.val.A G
  stitch {U V : Strip K a} (h : U ≤ V) :
    Stitch (Band.clip (U := V.val) (V := U.val) h).toRingHom (obj V) (obj U)
  refl (U : Strip K a) (x) : (stitch (le_refl U)).hom x = x
  trans {U V W : Strip K a} (h : U ≤ V) (k : V ≤ W) (x) :
    (stitch h).hom ((stitch k).hom x) = (stitch (h.trans k)).hom x

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] {a : ℝ}

/-- Equivariant map on the punctured disk out to radius r (≤ a). -/
structure Mark (π : H →* G) (D : Cloth K a H) (T : Cloth K a G) (r : ℝ) where
  map (U : Strip K a) (h : U.val.hi < r) : Shuttle π (D.obj U) (T.obj U)
  comm {U V : Strip K a} (h : U.val.hi < r) (k : V.val.hi < r) (l : U ≤ V) (x) :
    (map U h).hom ((T.stitch l).hom x) = (D.stitch l).hom ((map V k).hom x)

/-- Presentation as the standard root torsor. -/
structure Root {n : ℕ} (D : Cloth K a (rootsOfUnity n K)) where
  z (U : Strip K a) : D.obj U
  pow (U) : z U ^ n = algebraMap U.val.A (D.obj U) U.val.X
  stitch {U V} (h : U ≤ V) : (D.stitch h).hom (z V) = z U
  act (U) (ζ : rootsOfUnity n K) : (D.obj U).act ζ (z U) =
    algebraMap U.val.A (D.obj U) (algebraMap K U.val.A ζ.val) * z U
  universal (U : Strip K a) {L : Type} [CommRing L] (j : U.val.A →+* L)
      (y : L) (hy : y ^ n = j U.val.X) :
    ∃! s : Sol j (D.obj U), s (z U) = y

/-- Extension theorem for K, with auxiliary backing for interpretation.

* `extend`: Main extension statement. In particular isomorphisms
  (take H=G, π=id, noting also `iso`).
* `root`: We can also just take D to be the root system itself.
* `induced`: Two target torsors with maps, i.e. presentations as
  induced torsors, are uniquely isomorphic over those maps.
-/
structure MarkTheorem (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] : Prop where
  extend {G H : Type} [Group G] [Finite G] [Group H]
      {p : ℕ} (hp : p.Prime) (hg : IsPGroup p G)
      {a r : ℝ} (pos : 0 < r) (le : r ≤ a)
      {π : H →* G} {D : Cloth K a H} {T : Cloth K a G}
      (M : Mark π D T r) :
    let b := a * (‖(Nat.card G : K)‖ ^ 2)
    0 < b ∧ b ≤ a ∧
    b = a * (‖(p : K)^2‖ ^ (Real.logb p (Nat.card G))) ∧
    ∃ N : Mark π D T b, ∀ U h k, N.map U h = M.map U k
  cofinal {x y a : ℝ} (hx : 0 < x) (le : x ≤ y) (hy : y < a) :
    ∃ U : Strip K a, U.val.lo < x ∧ y < U.val.hi
  iso {G : Type} [Group G] {U : Band K} {D T : Weft U.A G}
      (s : Shuttle (.id G) D T) : Bijective s.hom
  root (a : ℝ) (n : ℕ) (hn : 0 < n) :
    ∃ D : Cloth K a (rootsOfUnity n K), Nonempty (Root D)
  induced {G H : Type} [Group G] [Group H] {a r : ℝ}
      {π : H →* G} {D : Cloth K a H} {T T' : Cloth K a G}
      (M : Mark π D T r) (M' : Mark π D T' r) :
    ∃! I : Mark (.id G) T T' r,
      ∀ U h x, (M.map U h).hom ((I.map U h).hom x) = (M'.map U h).hom x

def ArbitraryMark : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] [IsAlgClosed K], MarkTheorem K

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds
