module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Paths
public import OAI.NumberTheory.Transcendence.Lefschetz.TransportAlong

/-!
# Transport along paths, eventually

`Tameness` is an assembly node: roughly, the cohomology in fibers of
a cell is a local system on a finite semialgebraic stratification
of the base. Its transport is computed by taking the cohomology over
the path probe and restricting to endpoints. This is very convenient
for naturality.

This file sets up the transport API, building on the rigidity class
`Cell.Stiff` of the earlier six-paper development.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Tame

open AlgebraicGeometry CategoryTheory Filter Set Topology
open Geo Betti
open scoped unitInterval

variable {B C : Type} [SACoord B] [SACoord C]
    {S T : Scheme.{0}}

/-- Separated finite type over ℚ. -/
class QBase (S : Scheme.{0}) : Prop where
  exists_sft : ∃ π : S ⟶ Sp ℚ, IsSFT π

instance [QBase S] (X : SFT S) : QBase X.X where
  exists_sft :=
    let ⟨π, _⟩ := QBase.exists_sft (S := S)
    ⟨X.π ≫ π, inferInstance⟩

instance (A : Type) [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A] : QBase (Sp A) where
  exists_sft := by
    refine ⟨Sp.map (algebraMap ℚ A), { toLocallyOfFiniteType := ?_ }⟩
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

instance [QBase S] (k : Set ℝ) : SASpace k (S.pt ℂ) := by
  obtain ⟨π, _⟩ := QBase.exists_sft (S := S)
  let b := Sp.pt (algebraMap ℚ ℂ)
  have : SASpace k (π.An b) := inferInstance
  have eq (s : S.pt ℂ) : π.pt s = b := Sp.ptEquiv.injective (Subsingleton.elim ..)
  let e : S.pt ℂ ≃ₜ π.An b :=
    { toFun := fun s => ⟨s, eq s⟩
      invFun := Subtype.val
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  exact SASpace.of_homeomorph e (SA.subtype_iff.mpr SA.self) SA.self.val

variable {X Y : Cell (SFT S)} {Z : Cell (SFT T)}
    {γ : I → S.pt ℂ} {δ : I → T.pt ℂ}
    {R R' : Type} [Ring R] [Ring R'] {i : ℤ}

/-- Good path condition: stiffness over the interval. -/
structure Regular (X : Cell (SFT S)) (γ : I → S.pt ℂ) : Prop where
  cont : Continuous γ
  stiff : X.Stiff (SFT.anOver S) (⟨γ, cont⟩ : C(I, S.pt ℂ))

/-- The identity path of the unit interval. -/
def intervalPath : Path (0 : I) 1 where
  toContinuousMap := .id I
  source' := rfl
  target' := rfl

namespace Regular

variable (h : Regular X γ)
include h

/-- Transport along a good path. -/
def tr (R : Type) [Ring R] (i : ℤ) : X.HB (γ 0) R i ≃ₗ[R] X.HB (γ 1) R i :=
  h.stiff.trPath R i intervalPath

lemma bijective_ev (R : Type) [Ring R] (i : ℤ) (t : I) :
    Function.Bijective (X.evB R i (T := I) ⟨γ,h.cont⟩ t rfl) :=
  h.stiff.bijective R i intervalPath.toContinuousMap t (.interval _) rfl

lemma tr_ev (R : Type) [Ring R] (i : ℤ) (z : X.probeB (T := I) ⟨γ,h.cont⟩ R i) :
    h.tr R i (X.evB R i (T := I) ⟨γ,h.cont⟩ 0 rfl z) =
      X.evB R i (T := I) ⟨γ,h.cont⟩ 1 rfl z :=
  h.stiff.trPath_path R i intervalPath z

lemma linked_iff {x : X.HB (γ 0) R i} {y : X.HB (γ 1) R i} :
    Linked X γ R i x y ↔ h.tr R i x = y := by
  constructor
  · rintro ⟨_,z,rfl,rfl⟩
    exact h.tr_ev R i z
  · rintro rfl
    exact ⟨h.cont, h.stiff.trPath_exists R i intervalPath x⟩

lemma linked (x : X.HB (γ 0) R i) :
    Linked X γ R i x (h.tr R i x) :=
  h.linked_iff.mpr rfl

end Regular

variable {s : B → S.pt ℂ}

namespace Linked

lemma zero (X : Cell (SFT S)) (h : Continuous γ) (R : Type) [Ring R] (i : ℤ) :
    Linked X γ R i 0 0 :=
  ⟨h,0,map_zero _,map_zero _⟩

variable {x x' : X.HB (γ 0) R i} {y y' : X.HB (γ 1) R i}

lemma add (h : Linked X γ R i x y) (k : Linked X γ R i x' y') :
    Linked X γ R i (x+x') (y+y') :=
  let ⟨hc,z,h₀,h₁⟩ := h
  let ⟨_,z',k₀,k₁⟩ := k
  ⟨hc,z+z', by rw [map_add,h₀,k₀], by rw [map_add,h₁,k₁]⟩

lemma smul (h : Linked X γ R i x y) (r : R) :
    Linked X γ R i (r • x) (r • y) :=
  let ⟨hc,z,h₀,h₁⟩ := h
  ⟨hc,r • z, by rw [map_smul,h₀], by rw [map_smul,h₁]⟩

lemma pull (h : Linked X γ R i x y) (f : Y ⟶ X) :
    Linked Y γ R i (Cell.pullB _ R i f x) (Cell.pullB _ R i f y) := by
  obtain ⟨hc,z,rfl,rfl⟩ := h
  exact ⟨hc,Cell.pullS _ R i f z, (Cell.pullS_evB ..).symm, (Cell.pullS_evB ..).symm⟩

lemma post (h : Linked X γ R i x y) (f : R →+ R') :
    Linked X γ R' i (X.postS _ i f x) (X.postS _ i f y) := by
  obtain ⟨hc,z,rfl,rfl⟩ := h
  exact ⟨hc,X.postS _ i f z, (Cell.postS_evB ..).symm, (Cell.postS_evB ..).symm⟩

lemma along {u : S ⟶ T} {x : Z.HB (δ 0) R i} {y : Z.HB (δ 1) R i}
    (h : Linked Z δ R i x y) (f : X.Along Z u) (hγ : Continuous γ)
    (hu : ∀ t, u.pt (γ t) = δ t) :
    Linked X γ R i (f.pullB R i (hu 0) x) (f.pullB R i (hu 1) y) := by
  obtain ⟨hδ,z,rfl,rfl⟩ := h
  let e : C(I, S.pt ℂ) := ⟨γ,hγ⟩
  let d : C(I, T.pt ℂ) := ⟨δ,hδ⟩
  change ∀ t, u.pt (e t) = d t at hu
  exact ⟨hγ, f.probePull R i hu z,
    f.evB_probePull R i hu 0 rfl rfl _ z, f.evB_probePull R i hu 1 rfl rfl _ z⟩

variable {D : Type} [TopologicalSpace D]

lemma probe (e : C(D, S.pt ℂ)) (p : C(I, D))
    (hp : ∀ t, e (p t) = γ t) (z : X.probeB e R i) :
    Linked X γ R i (X.evB R i e (p 0) (hp 0) z) (X.evB R i e (p 1) (hp 1) z) :=
  ⟨(e.comp p).continuous.congr hp, X.resB R i _ e p hp z,
    X.evB_resB .., X.evB_resB ..⟩

lemma const (b : S.pt ℂ) (x : X.HB b R i) :
    Linked X (fun _ => b) R i x x := by
  -- Pull to the constant probe via the projection to the fiber.
  let e : C(I, S.pt ℂ) := .const I b

  have he : ∀ t, e t ∈ ({b} : Set (S.pt ℂ)) := fun _ => rfl
  let D := SFT.anOver S
  let z : X.probeB e R i := X.natS R i (D.whiskerLeft (SpaceOver.probeOnSet e he)) x
  have hz (t : I) : X.evB R i e t rfl z = x :=
    (X.evS_onSet D R i e he t rfl x).trans (LinearMap.congr_fun (X.natS_id R i) x)
  exact ⟨continuous_const,z,hz 0,hz 1⟩

/-- Linkage equals transport when lifting the path **literally**
through a stiff probe. -/
lemma stiff_iff (e : C(D, S.pt ℂ)) (st : X.Stiff (SFT.anOver S) e)
    (p : C(I, D)) (x : X.HB (e (p 0)) R i) (y : X.HB (e (p 1)) R i) :
    Linked X (fun t => e (p t)) R i x y ↔
      st.tr R i (.mk (⟨p,rfl,rfl⟩ : Path (p 0) (p 1))) x = y :=
  let h : Regular X (fun t => e (p t)) := ⟨(e.comp p).continuous, st.comp p⟩
  h.linked_iff

end Linked

lemma linked_stiff_path {D : Type} [TopologicalSpace D] (e : C(D, S.pt ℂ))
    (st : X.Stiff (SFT.anOver S) e) (x : ∀ d, X.HB (e d) R i)
    {a b : D} (p : Path a b) :
    Linked X (fun t => e (p t)) R i (x (p 0)) (x (p 1)) ↔
      st.tr R i (.mk p) (x a) = x b := by
  rcases p with ⟨p,rfl,rfl⟩
  exact Linked.stiff_iff ..

namespace Sect

lemma zero [QBase S] (X : Cell (SFT S)) (hs : SA ∅ s) (R : Type) [Ring R] (i : ℤ) :
    Sect X s R i (fun _ => 0) :=
  (eventually_continuous_comp hs).mono fun _ h => .zero X h R i

lemma const (s : S.pt ℂ) (x : X.HB s R i) :
    Sect X (fun _ : B => s) R i (fun _ => x) :=
  Eventually.of_forall fun _ => .const s x

variable {x y : ∀ b, X.HB (s b) R i}

lemma congr (h : Sect X s R i x) (e : ∀ b, x b = y b) : Sect X s R i y :=
  (funext e : x = y) ▸ h

lemma add (h : Sect X s R i x) (k : Sect X s R i y) :
    Sect X s R i (fun b => x b + y b) := by
  filter_upwards [h,k] with p hp kp
  exact hp.add kp

lemma smul (h : Sect X s R i x) {r : B → R} (hr : Step r) :
    Sect X s R i (fun b => r b • x b) := by
  filter_upwards [h,hr] with p hp he
  rw [he]
  exact hp.smul _

lemma comp (h : Sect X s R i x) {f : C → B} (hf : SA ∅ f) :
    Sect X (fun c => s (f c)) R i (fun c => x (f c)) :=
  (tendsto hf).eventually h

lemma glue {ι : Sort*} [Finite ι] (u : ι → Set B)
    (hu : ∀ i, SA ∅ (fun b => b ∈ u i)) (cov : ∀ b, ∃ i, b ∈ u i)
    (h : ∀ j, Sect X (fun b : u j => s b) R i (fun b => x b)) :
    Sect X s R i x :=
  Tame.glue (P := fun p => Linked X (fun t => s (p t)) R i (x (p 0)) (x (p 1))) u hu cov h

lemma pull (h : Sect X s R i x) (f : Y ⟶ X) :
    Sect Y s R i (fun b => Cell.pullB _ R i f (x b)) :=
  Eventually.mono h fun _ hp => hp.pull f

lemma post (h : Sect X s R i x) (f : R →+ R') :
    Sect X s R' i (fun b => X.postS _ i f (x b)) :=
  Eventually.mono h fun _ hp => hp.post f

lemma along [QBase S] {t : B → T.pt ℂ} {x : ∀ b, Z.HB (t b) R i}
    (h : Sect Z t R i x) {u : S ⟶ T} (f : X.Along Z u)
    (hs : SA ∅ s) (hu : ∀ b, u.pt (s b) = t b) :
    Sect X s R i (fun b => f.pullB R i (hu b) (x b)) := by
  filter_upwards [h, eventually_continuous_comp hs] with p hp hc
  exact hp.along f hc fun _ => hu _

/-- On a semialgebraic piece probed by a stiff family, every flat section
is a tame section. -/
lemma of_flat [TopologicalSpace B] [SASpace ∅ B]
    (e : C(B, S.pt ℂ)) (st : X.Stiff (SFT.anOver S) e)
    (x : ∀ b, X.HB (e b) R i)
    (h : ∀ a b (p : Path a b), st.tr R i (.mk p) (x a) = x b) :
    Sect X e R i x := by
  filter_upwards [eventually_continuous B] with p hp
  let q : Path (p 0) (p 1) := ⟨⟨p,hp⟩,rfl,rfl⟩
  exact (linked_stiff_path e st x q).mpr (h _ _ q)

end Sect

section
variable [TopologicalSpace B]

/-- A semialgebraic cell in B, i.e., a semialgebraic copy of ℝⁿ. -/
structure IsPiece (s : Set B) : Prop where
  sa : SA ∅ (fun b => b ∈ s)
  chart : ∃ (n : ℕ) (e : s ≃ₜ (Fin n → ℝ)), SA ∅ e ∧ SA ∅ e.symm

/-- A partition into finitely many semialgebraic cells. -/
structure Partition (B : Type) [SACoord B] [TopologicalSpace B] where
  Index : Type
  [finite : Finite Index]
  U : Index → Set B
  piece : ∀ i, IsPiece (U i)
  unique : ∀ b, ∃! i, b ∈ U i

attribute [instance] Partition.finite

variable [TopologicalSpace C]

/-- Semialgebraic product trivialization of a family over s. -/
def IsProduct (q : C → B) (s : Set B) : Prop :=
  ∃ (F : Type) (_ : SACoord F) (_ : TopologicalSpace F) (_ : SASpace ∅ F)
    (e : (q ⁻¹' s) ≃ₜ F × s), SA ∅ e ∧ SA ∅ e.symm ∧ ∀ c, (e c).2.val = q c

end

/-- Semialgebraic triviality and other structure theory. -/
class Hardt : Prop where
  /-- Trivialize a continuous semialgebraic map over a finite partition. -/
  trivial {B C : Type} [SACoord B] [TopologicalSpace B] [SASpace ∅ B]
    [SACoord C] [TopologicalSpace C] [SASpace ∅ C]
    (q : C → B) (hq : SA ∅ q) (hc : Continuous q) :
    ∃ p : Partition B, ∀ i, IsProduct q (p.U i)
  /-- Translate the filter on paths to the partition formulation. -/
  partition {B : Type} [SACoord B] [TopologicalSpace B] [SASpace ∅ B]
    {P : (I → B) → Prop} (h : ∀ᶠ p in paths B, P p) :
    ∃ p : Partition B, ∀ i (c : C(I, p.U i)), P (fun t => c t)
  /-- Along paths (eventually), a semialgebraic family of continuous maps
  out of a compact space varies continuously. -/
  joint {B C D : Type} [SACoord B] [SAObject ∅ B]
    [SACoord C] [TopologicalSpace C] [SASpace ∅ C] [CompactSpace C]
    [SACoord D] [TopologicalSpace D] [SASpace ∅ D]
    (f : B → C → D) (hf : SA ∅ (fun x : B × C => f x.1 x.2))
    (hc : ∀ b, Continuous (f b)) :
    ∀ᶠ p in paths B, Continuous (fun x : I × C => f (p x.1) x.2)

/-- A semialgebraic property true at all generic points of an integral
affine scheme is generically true (on an open subscheme). -/
class GenericTransfer : Prop where
  generic {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A] [IsDomain A]
    (P : (Sp A).pt ℂ → Prop) (hp : SA ∅ P)
    (h : ∀ s, Function.Injective s.toRingHom → P s) :
    ∃ a : A, a ≠ 0 ∧ ∀ s : (Sp A).pt ℂ, s.toRingHom a ≠ 0 → P s

/-- Assembly node providing the main ingredients on tame sections
(in particular, `regular`).

We also bundle `GenericTransfer`, `Geo.SATopology` and `Hardt` as
convenient for downstream applications.
-/
class Tameness : Prop extends GenericTransfer, Geo.SATopology, Hardt where
  regular {S : Scheme.{0}} [QBase S] (X : Cell (SFT S)) :
    ∀ᶠ γ in paths (S.pt ℂ), Regular X γ
  piece_stiff {S : Scheme.{0}} [QBase S] (X : Cell (SFT S))
    {B : Type} [SACoord B] [TopologicalSpace B] [SASpace ∅ B]
    {s : B → S.pt ℂ} (hs : SA ∅ s)
    {P : (I → B) → Prop} (h : ∀ᶠ p in paths B, P p) :
    ∃ p : Partition B, ∀ i,
      (∀ c : C(I, p.U i), P (fun t => c t)) ∧
      ∃ hc : Continuous (fun b : p.U i => s b),
        X.Stiff (SFT.anOver S) (⟨_,hc⟩ : C(p.U i, S.pt ℂ))

variable [Tameness] [QBase S]

lemma eventually_regular (X : Cell (SFT S)) (hs : SA ∅ s) :
    ∀ᶠ p in paths B, Regular X (fun t => s (p t)) :=
  (tendsto hs).eventually (Tameness.regular X)

lemma step_finrank (X : Cell (SFT S)) (R : Type) [Ring R] (i : ℤ) :
    Step (fun s => Module.finrank R (X.HB s R i)) := by
  filter_upwards [Tameness.regular X] with _ h
  exact (h.tr R i).finrank_eq

lemma Sect.step_eq (hs : SA ∅ s) {x y : ∀ b, X.HB (s b) R i}
    (hx : Sect X s R i x) (hy : Sect X s R i y) :
    Step (fun b => x b = y b) := by
  filter_upwards [eventually_regular X hs, hx, hy] with p h k l
  exact propext (by
    rw [← h.linked_iff.mp k, ← h.linked_iff.mp l]
    exact (h.tr R i).injective.eq_iff.symm)

/-- Exact meaning of the tame section condition.

A finite tuple of sections is tame iff piecewise flat: there is a partition
into finitely many semialgebraic cells, over each of which X is stiff and
each section is flat. We may even refine to ensure any given eventual
property of paths (e.g., staying in given semialgebraic sets).
-/
theorem sect_iff [TopologicalSpace B] [SASpace ∅ B] (hs : SA ∅ s)
    {ι : Type*} [Finite ι] (x : ι → ∀ b, X.HB (s b) R i)
    {P : (I → B) → Prop} (h : ∀ᶠ p in paths B, P p) :
    (∀ j, Sect X s R i (x j)) ↔
      ∃ p : Partition B, ∀ k,
        (∀ c : C(I, p.U k), P (fun t => c t)) ∧
        ∃ (hc : Continuous (fun b : p.U k => s b))
          (st : X.Stiff (SFT.anOver S) (⟨_,hc⟩ : C(p.U k, S.pt ℂ))),
          ∀ j (a b : p.U k) (q : Path a b), st.tr R i (.mk q) (x j a) = x j b := by
  constructor
  · intro ht
    obtain ⟨p,hp⟩ := Tameness.piece_stiff X hs (h.and (eventually_all.mpr ht))
    refine ⟨p, fun k => ?_⟩
    obtain ⟨hP,hc,st⟩ := hp k
    refine ⟨fun c => (hP c).1, hc, st, fun j a b q => ?_⟩
    exact (linked_stiff_path _ st (fun b => x j b) q).mp ((hP q.toContinuousMap).2 j)

  · rintro ⟨p,hp⟩ j
    refine Sect.glue p.U (fun k => (p.piece k).sa) (fun b => (p.unique b).exists) fun k => ?_
    have := SASpace.subtype (p.piece k).sa
    obtain ⟨_,_,st,H⟩ := hp k
    exact Sect.of_flat _ st (fun b => x j b) (H j)

end OAI.NumberTheory.Transcendence.PeriodRelations.Tame
