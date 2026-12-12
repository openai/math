module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Transport
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Integral Betti frames

API on the Tameness input. The selection principle is useful:
if for each b we can find a tuple of cohomology classes in the fiber,
satisfying some condition stable under transport along paths
(eventually), we can make such a choice tamely.

In particular, as soon as rank is constant, we can find a
BFrame (piecewise flat integral Betti basis). Transport in that frame
thus gives constant coordinates along paths, eventually; this also
makes matrices of cell maps and other operations step functions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Tame

open AlgebraicGeometry CategoryTheory Filter Set Topology
open Geo Betti
open scoped unitInterval

open Module

variable {B : Type} [SACoord B] {S T : Scheme.{0}}
    {X Y : Cell (SFT S)} {Z : Cell (SFT T)} {s : B → S.pt ℂ}
    {i : ℤ} {m n : Type}

section Partition
variable [TopologicalSpace B]

lemma IsPiece.contractible {U : Set B} (h : IsPiece U) :
    ContractibleSpace U :=
  let ⟨_,e,_⟩ := h.chart
  e.contractibleSpace

lemma IsPiece.space [SASpace ∅ B] {U : Set B} (h : IsPiece U) :
    SASpace ∅ U := SASpace.subtype h.sa

namespace Partition

variable (p : Partition B)

def part (b : B) : p.Index :=
  (p.unique b).exists.choose

lemma mem_part (b : B) : b ∈ p.U (p.part b) :=
  (p.unique b).exists.choose_spec

lemma part_eq {b : B} {j : p.Index} (h : b ∈ p.U j) : p.part b = j :=
  (p.unique b).unique (p.mem_part b) h

variable {α : B → Sort*}

def glue (f : ∀ j, ∀ b : p.U j, α b) (b : B) : α b :=
  f (p.part b) ⟨b, p.mem_part b⟩

lemma glue_apply (f : ∀ j, ∀ b : p.U j, α b) (j : p.Index) (b : p.U j) :
    p.glue f b = f j b := by
  rcases b with ⟨b,hb⟩
  obtain rfl := p.part_eq hb
  rfl

lemma cover (b : B) : ∃ j, b ∈ p.U j := (p.unique b).exists

lemma sa (j : p.Index) : SA ∅ (fun b => b ∈ p.U j) := (p.piece j).sa

lemma step_part : Step p.part :=
  Step.glue p.U p.sa p.cover fun j => (Step.const j).congr fun b => (p.part_eq b.property).symm

end Partition
end Partition

section Selection

variable [Tameness] [QBase S] [TopologicalSpace B] [SASpace ∅ B]
    {R : Type} [Ring R] {ι : Type*}

/-- Choose a tuple of classes tamely (even an infinite tuple, with a
simultaneous eventual guarantee) given pointwise existence under a
constraint respected by transport. -/
lemma select (hs : SA ∅ s) (P : ∀ b, (ι → X.HB (s b) R i) → Prop)
    (ex : ∀ b, ∃ x, P b x)
    (stable : ∀ᶠ (p : I → B) in paths B, ∀ (h : Regular X (fun t => s (p t))) x,
      P (p 0) x → P (p 1) (fun j => h.tr R i (x j))) :
    ∃ x : ∀ b, ι → X.HB (s b) R i, (∀ b, P b (x b)) ∧
      ∀ᶠ (p : I → B) in paths B, ∀ j,
        Linked X (fun t => s (p t)) R i (x (p 0) j) (x (p 1) j) := by
  obtain ⟨q,hq⟩ := Tameness.piece_stiff X hs stable
  let A (b : B) := ι → X.HB (s b) R i
  have localPiece (k : q.Index) : ∃ x : ∀ b : q.U k, A b, (∀ b : q.U k, P b (x b)) ∧
      ∀ᶠ (p : I → q.U k) in paths (q.U k), ∀ j,
        Linked X (fun t => s (p t)) R i (x (p 0) j) (x (p 1) j) := by
    have := (q.piece k).contractible
    have := (q.piece k).space
    obtain ⟨move,hc,st⟩ := hq k
    let e : C(q.U k, S.pt ℂ) := ⟨_,hc⟩

    have move' {a b : q.U k} (r : Path a b) (x : A a) (hx : P a x) :
        P b (fun j => st.tr R i (.mk r) (x j)) := by
      rcases r with ⟨r,rfl,rfl⟩
      exact move r ⟨(e.comp r).continuous, st.comp r⟩ x hx
    obtain ⟨a⟩ := (inferInstance : Nonempty (q.U k))
    obtain ⟨x,hx⟩ := ex a
    let r (b : q.U k) : Path.Homotopic.Quotient a b := .mk (PathConnectedSpace.somePath a b)
    refine ⟨fun b j => st.tr R i (r b) (x j), fun b => move' _ x hx, ?_⟩
    filter_upwards [eventually_continuous (q.U k)] with p hp j
    refine (Linked.stiff_iff e st ⟨p,hp⟩ _ _).mpr ?_
    exact (st.tr_trans_apply R i (r (p 0)) _ (x j)).symm.trans
      (congrArg (fun v => st.tr R i v (x j)) (Subsingleton.elim ..))
  choose x hx h using localPiece
  let y := q.glue (α := A) x
  have eq := q.glue_apply (α := A) x
  refine ⟨y, fun b => hx (q.part b) ⟨b,q.mem_part b⟩, ?_⟩
  refine glue q.U q.sa q.cover fun k => ?_
  filter_upwards [h k] with p hp j
  rw [show y (p 0) = _ from eq k (p 0), show y (p 1) = _ from eq k (p 1)]
  exact hp j

lemma select_one (hs : SA ∅ s) (P : ∀ b, X.HB (s b) R i → Prop)
    (ex : ∀ b, ∃ x, P b x)
    (stable : ∀ᶠ (p : I → B) in paths B, ∀ (h : Regular X (fun t => s (p t))) x,
      P (p 0) x → P (p 1) (h.tr R i x)) :
    ∃ x, Sect X s R i x ∧ ∀ b, P b (x b) := by
  have ex' (b : B) : ∃ x : Unit → X.HB (s b) R i, P b (x ()) :=
    let ⟨x,h⟩ := ex b
    ⟨fun _ => x,h⟩
  obtain ⟨x,hx,h⟩ := select hs (fun b x => P b (x ())) ex'
    (stable.mono fun _ hp h x => hp h (x ()))
  exact ⟨fun b => x b (), h.mono (fun _ hp => hp ()), hx⟩

end Selection

section Transport

variable {γ : I → S.pt ℂ}

lemma Regular.post (h : Regular X γ)
    {R R' : Type} [Ring R] [Ring R'] (f : R →+ R')
    (x : X.HB (γ 0) R i) :
    h.tr R' i (X.postS _ i f x) = X.postS _ i f (h.tr R i x) :=
  h.linked_iff.mp ((h.linked x).post f)

lemma Regular.castB (h : Regular X γ) (R R' : Type)
    [CommRing R] [CommRing R'] [Algebra R R'] (x : X.HB (γ 0) R i) :
    h.tr R' i (X.castB _ i R R' x) = X.castB _ i R R' (h.tr R i x) :=
  h.post (algebraMap R R').toAddMonoidHom x

set_option backward.isDefEq.respectTransparency false in
lemma map_integral {s : S.pt ℂ} {t : T.pt ℂ}
    {b : Basis n ℚ (X.HB s ℚ i)} (hb : X.IntegralBasis s i b)
    (u : X.HB s ℤ i ≃ₗ[ℤ] Z.HB t ℤ i)
    (v : X.HB s ℚ i ≃ₗ[ℚ] Z.HB t ℚ i)
    (h : ∀ x, Z.castB _ i ℤ ℚ (u x) = v (X.castB _ i ℤ ℚ x)) :
    Z.IntegralBasis t i (b.map v) :=
  hb.transport u (v.toLinearMap.restrictScalars ℤ) h
    (by rw [u.surjective.range_eq, Submodule.span_univ])
    (fun j => b.map_apply v j)

lemma Regular.integral (h : Regular X γ)
    {b : Basis n ℚ (X.HB (γ 0) ℚ i)} (hb : X.IntegralBasis _ i b) :
    X.IntegralBasis _ i (b.map (h.tr ℚ i)) :=
  map_integral hb (h.tr ℤ i) _ (fun x => (h.castB ℤ ℚ x).symm)

lemma cart_integral {s : S.pt ℂ} {t : T.pt ℂ} {u : S ⟶ T}
    {f : X.Along Z u} (hf : f.IsCart) (h : u.pt s = t)
    {b : Basis n ℚ (Z.HB t ℚ i)} (hb : Z.IntegralBasis _ i b) :
    X.IntegralBasis _ i (b.map (hf.pullBEquiv ℚ i h)) :=
  map_integral hb (hf.pullBEquiv ℤ i h) _ (f.postS_pullB i h (algebraMap ℤ ℚ).toAddMonoidHom)

end Transport

namespace BFrame

def reindex (b : BFrame X i n) (e : n ≃ m) : BFrame X i m where
  b s := (b.b s).reindex e
  integral s := (b.integral s).reindex e
  sect j := (b.sect (e.symm j)).congr fun _ => by simp

/-- Marking on a base change. -/
def restrict [QBase S] (b : BFrame Z i n) {u : S ⟶ T}
    {f : X.Along Z u} (hf : f.IsCart) : BFrame X i n where
  b s := (b.b (u.pt s)).map (hf.pullBEquiv ℚ i rfl)
  integral _ := cart_integral hf rfl (b.integral _)
  sect j :=
    (((b.sect j).comp (SA.pt u)).along f SA.self (fun _ => rfl)).congr fun s =>
      ((b.b (u.pt s)).map_apply (hf.pullBEquiv ℚ i (s := s) rfl) j).symm

lemma restrict_b [QBase S] (b : BFrame Z i n) {u : S ⟶ T}
    {f : X.Along Z u} (hf : f.IsCart) {s : S.pt ℂ} {t : T.pt ℂ} (h : u.pt s = t) :
    (b.restrict hf).b s = (b.b t).map (hf.pullBEquiv ℚ i h) := by
  subst t
  rfl

lemma restrict_apply [QBase S] (b : BFrame Z i n) {u : S ⟶ T}
    {f : X.Along Z u} (hf : f.IsCart) {s : S.pt ℂ} {t : T.pt ℂ} (h : u.pt s = t) (j : n) :
    (b.restrict hf).b s j = f.pullB ℚ i h (b.b t j) := by
  rw [restrict_b b hf h, Basis.map_apply]
  rfl

end BFrame

section Existence

variable [Tameness] [QBase S] [Cell.HBFinite]

/-- Constant rank on an SA parameter space gives an integral frame of
tame sections. -/
lemma exists_basis [TopologicalSpace B] [SASpace ∅ B] (hs : SA ∅ s)
    (X : Cell (SFT S)) (i : ℤ) (n : Type) [Finite n]
    (hr : ∀ b, Module.finrank ℚ (X.HB (s b) ℚ i) = Nat.card n) :
    ∃ e : ∀ b, Basis n ℚ (X.HB (s b) ℚ i),
      (∀ b, X.IntegralBasis _ i (e b)) ∧
      ∀ j, Sect X s ℚ i (fun b => e b j) := by
  let P (b : B) (x : n → X.HB (s b) ℚ i) :=
    ∃ e : Basis n ℚ (X.HB (s b) ℚ i), X.IntegralBasis _ i e ∧ ∀ j, e j = x j
  have ex (b) : ∃ x, P b x := by
    obtain ⟨k,d,hd⟩ := X.exists_integralBasis (s b) i
    have eq := (Module.finrank_eq_nat_card_basis d).symm.trans (hr b)
    obtain ⟨q⟩ := Finite.card_eq.mp eq
    exact ⟨_, d.reindex q, hd.reindex q, fun _ => rfl⟩
  obtain ⟨x,hx,h⟩ := select hs P ex (Eventually.of_forall (by
    rintro p r x ⟨e,he,k⟩
    exact ⟨_, r.integral he, fun j => by rw [Basis.map_apply, k]⟩))
  choose e he k using hx
  exact ⟨e,he,fun j => Sect.congr (x := fun b => x b j)
    (h.mono fun _ hp => hp j) (fun b => (k b j).symm)⟩

lemma exists_BFrame (X : Cell (SFT S)) (i : ℤ) (n : Type) [Finite n]
    (hr : ∀ s, Module.finrank ℚ (X.HB s ℚ i) = Nat.card n) :
    Nonempty (BFrame X i n) :=
  let ⟨e,he,h⟩ := exists_basis SA.self X i n hr
  ⟨⟨e,he,h⟩⟩

end Existence

section Coordinates

variable [Tameness] [QBase S] {R : Type} [Ring R] {ι : Type*} [Finite ι]
    (hs : SA ∅ s) (e : ∀ b, Basis ι R (X.HB (s b) R i))
    (he : ∀ j, Sect X s R i (fun b => e b j))
include hs he

lemma basis_regular :
    ∀ᶠ (p : I → B) in paths B,
      ∃ h : Regular X (fun t => s (p t)),
        (e (p 0)).map (h.tr R i) = e (p 1) := by
  filter_upwards [eventually_regular X hs, eventually_all.mpr he] with p h hp
  refine ⟨h, ?_⟩
  ext j
  rw [Basis.map_apply]
  exact h.linked_iff.mp (hp j)

lemma basis_linked_iff :
    ∀ᶠ (p : I → B) in paths B, ∀ x y,
      Linked X (fun t => s (p t)) R i x y ↔ (e (p 0)).repr x = (e (p 1)).repr y := by
  filter_upwards [basis_regular hs e he] with p hp x y
  obtain ⟨h,eq⟩ := hp
  rw [h.linked_iff, ← eq, Basis.map_repr, LinearEquiv.trans_apply,
    (e (p 0)).repr.injective.eq_iff]
  exact (h.tr R i).eq_symm_apply.symm

lemma basis_repr_iff (x : ∀ b, X.HB (s b) R i) :
    Sect X s R i x ↔ Step (fun b => (e b).repr (x b)) :=
  eventually_congr ((basis_linked_iff hs e he).mono fun _ hp => hp _ _)

lemma basis_step_repr {x : ∀ b, X.HB (s b) R i} (hx : Sect X s R i x) :
    Step (fun b => (e b).repr (x b)) :=
  (basis_repr_iff hs e he _).mp hx

end Coordinates

lemma Step.matrix {ι κ R : Type*} [Finite ι] [Finite κ] {f : B → Matrix ι κ R}
    (h : ∀ i j, Step (fun b => f b i j)) : Step f := by
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h i)] with p hp
  exact Matrix.ext hp

namespace BFrame

variable (d : BFrame X i n)

lemma sect_comp (hs : SA ∅ s) (j : n) :
    Sect X s ℚ i (fun b => d.b (s b) j) :=
  (d.sect j).comp hs

include d in
lemma finrank (s : S.pt ℂ) :
    Module.finrank ℚ (X.HB s ℚ i) = Nat.card n := by
  exact Module.finrank_eq_nat_card_basis (d.b s)

variable [Tameness] [QBase S] [Finite n]

lemma regular :
    ∀ᶠ (γ : I → S.pt ℂ) in paths (S.pt ℂ), ∃ h : Regular X γ,
      (d.b (γ 0)).map (h.tr ℚ i) = d.b (γ 1) :=
  basis_regular SA.self d.b d.sect

lemma linked_iff :
    ∀ᶠ (γ : I → S.pt ℂ) in paths (S.pt ℂ), ∀ x y,
      Linked X γ ℚ i x y ↔ (d.b (γ 0)).repr x = (d.b (γ 1)).repr y :=
  basis_linked_iff SA.self d.b d.sect

lemma repr_iff (hs : SA ∅ s) (x : ∀ b, X.HB (s b) ℚ i) :
    Sect X s ℚ i x ↔ Step (fun b => (d.b (s b)).repr (x b)) :=
  basis_repr_iff hs (fun b => d.b (s b)) (d.sect_comp hs) x

lemma step_repr (hs : SA ∅ s) {x : ∀ b, X.HB (s b) ℚ i} (hx : Sect X s ℚ i x) :
    Step (fun b => (d.b (s b)).repr (x b)) :=
  (d.repr_iff hs x).mp hx

lemma step_toMatrix (hs : SA ∅ s) {κ : Type*} [Finite κ]
    {x : ∀ b, κ → X.HB (s b) ℚ i} (hx : ∀ j, Sect X s ℚ i (fun b => x b j)) :
    Step (fun b => (d.b (s b)).toMatrix (x b)) := by
  refine Step.matrix fun a j => ?_
  simp only [Basis.toMatrix_apply]
  exact (d.step_repr hs (hx j)).map fun v => v a

lemma step_pull (e : BFrame Y i m) [Fintype m] [DecidableEq m]
    (f : X ⟶ Y) :
    Step (fun s => LinearMap.toMatrix (e.b s) (d.b s) (Cell.pullB s ℚ i f)) := by
  refine Step.matrix fun a j => ?_
  simp only [LinearMap.toMatrix_apply]
  exact (d.step_repr SA.self ((e.sect j).pull f)).map fun v => v a

lemma step_along (e : BFrame Z i m) [Fintype m] [DecidableEq m]
    {t : B → T.pt ℂ} (hs : SA ∅ s) {u : S ⟶ T} (f : X.Along Z u)
    (h : ∀ b, u.pt (s b) = t b) :
    Step (fun b => LinearMap.toMatrix (e.b (t b)) (d.b (s b)) (f.pullB ℚ i (h b))) := by
  have ht := ((SA.pt u).comp hs).congr h
  refine Step.matrix fun a j => ?_
  simp only [LinearMap.toMatrix_apply]
  exact (d.step_repr hs ((e.sect_comp ht j).along f hs h)).map fun v => v a

end BFrame

section Integral
variable [Tameness] [QBase S]

/-- Tame classes in the image under a coefficient change have tame lifts. -/
lemma Sect.lift [TopologicalSpace B] [SASpace ∅ B]
    {R R' : Type} [Ring R] [Ring R'] (hs : SA ∅ s)
    {x : ∀ b, X.HB (s b) R' i} (hx : Sect X s R' i x) (f : R →+ R')
    (ex : ∀ b, ∃ y, X.postS _ i f y = x b) :
    ∃ y, Sect X s R i y ∧ ∀ b, X.postS _ i f (y b) = x b := by
  refine select_one hs (fun b y => X.postS _ i f y = x b) ex ?_
  filter_upwards [hx] with p hp h y hy
  exact (h.post f y).symm.trans (by rw [hy]; exact h.linked_iff.mp hp)

lemma BFrame.lift (b : BFrame X i n) (j : n) :
    ∃ y, Sect X id ℤ i y ∧ ∀ s, X.castB s i ℤ ℚ (y s) = b.b s j :=
  (b.sect j).lift SA.self (algebraMap ℤ ℚ).toAddMonoidHom fun s => (b.integral s).lift j

lemma BFrame.step_coords (d : BFrame X i n) [Finite n] (hs : SA ∅ s)
    {x : ∀ b, X.HB (s b) ℤ i} (hx : Sect X s ℤ i x) :
    Step (fun b => (d.integral (s b)).coords (x b)) := by
  have h : Step (fun b => (d.b (s b)).repr (X.castB _ i ℤ ℚ (x b))) :=
    d.step_repr hs (hx.post (algebraMap ℤ ℚ).toAddMonoidHom)
  refine Step.of_imp h fun a b eq => funext fun j => ?_
  apply IsFractionRing.injective ℤ ℚ
  rw [IntegralBasis.coords_apply, IntegralBasis.coords_apply, eq]

end Integral

lemma Sect.castB {R : Type} [CommRing R] (A : Type) [CommRing A] [Algebra R A]
    {x : ∀ b, X.HB (s b) R i} (hx : Sect X s R i x) :
    Sect X s A i (fun b => X.castB _ i R A (x b)) :=
  hx.post (algebraMap R A).toAddMonoidHom

lemma BFrame.sect_castBasis [Cell.HBFinite] (d : BFrame X i n) (hs : SA ∅ s)
    (A : Type) [CommRing A] [Algebra ℚ A] (j : n) :
    Sect X s A i (fun b => X.castBasis _ i ℚ A (d.b (s b)) j) :=
  ((d.sect_comp hs j).castB A).congr fun _ => (Cell.castBasis_apply ..).symm

end OAI.NumberTheory.Transcendence.PeriodRelations.Tame
