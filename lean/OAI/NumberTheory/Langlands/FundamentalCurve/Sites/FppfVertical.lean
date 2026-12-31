module

public import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Joint
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Away
import OAI.NumberTheory.Langlands.FundamentalCurve.Fppf.Spark

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory
open Fppf

variable {k : Type} [Field k] {D : Display k} [IsSite D]
variable {X Y Z : D.Test}

private abbrev C (f : X ⟶ Y) := (coeff (baseMap f)).toRingHom

omit [IsSite D] in
private theorem Ccomp (f : X ⟶ Y) (g : Y ⟶ Z) :
    C (f ≫ g) = (C f).comp (C g) := by unfold C; rw [baseMap_comp]; rfl

omit [IsSite D] in
private theorem basic_fp (b : BasicCover X) (i : b.ι) :
    (C (b.f i)).FinitePresentation := by
  let := affAlg (baseMap (b.f i))
  change Algebra.FinitePresentation X.base.unop (b.Y i).base.unop
  rcases b.basic with ⟨a, _, h⟩ | ⟨_, h⟩
  · have : IsLocalization.Away (a i) (b.Y i).base.unop := h i
    exact IsLocalization.Away.finitePresentation (a i)
  · obtain ⟨_, ⟨m⟩⟩ := h i
    have := Module.Finite.of_basis m
    have := Module.Free.of_basis m
    have := Module.finitePresentation_of_projective X.base.unop (b.Y i).base.unop
    infer_instance

private theorem has_fp_cover {S : Sieve X} (h : S ∈ D.J X) :
    ∃ c : VCover X, ∀ i, S (c.f i) ∧ (C (c.f i)).FinitePresentation := by
  replace h := Built.of_mem h
  induction h with
  | @leaf X _ h =>
    have : (C (𝟙 X)).FinitePresentation := by
      unfold C; rw [baseMap_id]; exact RingHom.FinitePresentation.id _
    exact ⟨.id X, fun _ => ⟨h, this⟩⟩
  | node b _ ih =>
    choose c hc using ih
    refine ⟨b.vcover.bind c, fun t => ⟨(hc t.1 t.2).1, ?_⟩⟩
    change (C ((c t.1).f t.2 ≫ b.f t.1)).FinitePresentation
    rw [Ccomp]
    exact (hc t.1 t.2).2.comp (basic_fp b t.1)

private theorem ignite {S : Sieve X}
    (h : ∀ m : Ideal X.base.unop, m.IsMaximal →
      ∃ x ∉ m, ∀ (Z : D.Test) (g : Z ⟶ X), IsUnit (C g x) → S.pullback g ∈ D.J Z) :
    S ∈ D.J X := by
  let R := X.base.unop
  let T : Set R := {x | ∀ (Z : D.Test) (g : Z ⟶ X), IsUnit (C g x) → S.pullback g ∈ D.J Z}
  have : Ideal.span T = ⊤ := by
    by_contra n
    obtain ⟨m, p, l⟩ := Ideal.exists_le_maximal _ n
    obtain ⟨x, nx, hx⟩ := h m p
    exact nx (l (Ideal.subset_span hx))
  obtain ⟨t, l, s⟩ := (Ideal.span_eq_top_iff_finite T).mp this
  have a : AffBasic (fun x : t => (toAway R x).op) := Or.inl
    ⟨Subtype.val, by simpa using s, fun _ => principal_toAway ..⟩
  refine (BasicCover.lift X a).covering.trans (fun x => ?_)
  apply (show x.val ∈ T from l x.property)
  unfold C
  erw [BasicCover.base_lift]
  exact toAway_unit ..

private theorem burn {S : Sieve X} {T : Type} [CommRing T] [Algebra X.base.unop T]
    (l : Log X.base.unop T)
    (h : ∀ [Algebra k T] (d : D.Obj (Opposite.op (CommAlgCat.of k T)))
      (g : (⟨_, d⟩ : D.Test) ⟶ X), C g = algebraMap X.base.unop T →
        S.pullback g ∈ D.J _) :
    S ∈ D.J X := by
  let := ((algebraMap X.base.unop T).comp (algebraMap k X.base.unop)).toAlgebra
  let φ : (Opposite.op (CommAlgCat.of k T)) ⟶ X.base :=
    (CommAlgCat.ofHom (⟨algebraMap X.base.unop T, fun _ => rfl⟩ : X.base.unop →ₐ[k] T)).op
  have pf : PositiveFree φ := by
    change @Log X.base.unop T _ _ (algebraMap X.base.unop T).toAlgebra
    rw [toAlgebra_algebraMap]
    exact l
  let c := Lift.ofFlat X φ pf.flat
  have pf' : PositiveFree (baseMap c.f) := by rwa [c.base]
  apply (BasicCover.ofPositiveFree c.f c.cartesian pf').covering.trans
  intro _
  apply h c.data c.f
  unfold C; rw [c.base]; rfl

omit [IsSite D] in
private theorem propagate {S : Sieve X} {a : Y ⟶ X} (ca : Cartesian a) (sa : S a)
    {u : Z ⟶ X} (v : Y.base.unop →+* Z.base.unop)
    (e : C u = v.comp (C a)) : S.pullback u ∈ D.J Z := by
  let w : Y.base.unop →ₐ[k] Z.base.unop := ⟨v, fun r => by
    have eq : v (algebraMap k Y.base.unop r) = C u (algebraMap k X.base.unop r) := by
      rw [← (coeff (baseMap a)).commutes, e]; rfl
    exact eq.trans ((coeff (baseMap u)).commutes _)⟩
  obtain ⟨t, et, -⟩ := ca.exists_lift u (CommAlgCat.ofHom w).op (by
    apply Quiver.Hom.unop_inj
    exact CommAlgCat.hom_ext (AlgHom.ext (fun x => RingHom.congr_fun e x)))
  refine (Covering.id Z).sieve fun _ => ?_
  rw [Sieve.pullback_apply, Category.id_comp, ← et]
  exact S.downward_closed sa t

private theorem lit {S : Sieve X} {a : Y ⟶ X} (ca : Cartesian a) (sa : S a)
    {u : Z ⟶ X} (h : Lights (C a) (C u)) : S.pullback u ∈ D.J Z := by
  obtain ⟨T, _, _, l, v, e⟩ := h
  refine burn l (fun d g r => ?_)
  rw [← Sieve.pullback_comp]
  apply propagate ca sa v
  rw [Ccomp, r]
  exact RingHom.ext fun x => (e x).symm

private theorem flared {S : Sieve X} {a : Y ⟶ X} (ca : Cartesian a) (sa : S a)
    {u : Z ⟶ X} (h : Flares (C a) (C u)) : S.pullback u ∈ D.J Z := by
  obtain ⟨T, _, _, l, h⟩ := h
  refine burn l (fun d g r => ignite (fun w p => ?_))
  obtain ⟨x, n, hx⟩ := h w p.isPrime
  refine ⟨x, n, fun _ v hv => ?_⟩
  rw [← Sieve.pullback_comp (f := g), ← Sieve.pullback_comp]
  apply lit ca sa
  rw [Ccomp, Ccomp, r]
  exact hx (C v) hv

variable [Infinite k]

/-- A vertical fppf covering family covers for the topology defined via principal covers
and positive finite free extensions. -/
public theorem covering_fppf {ι : Type*} {Y : ι → D.Test} {f : ∀ i, Y i ⟶ X}
    (flat : ∀ i, VFlat (f i))
    (fp : ∀ i, (coeff (baseMap (f i))).toRingHom.FinitePresentation)
    (joint : Joint (fun i => baseMap (f i))) :
    Covering f := by
  apply ignite
  intro m p
  obtain ⟨i, y, e⟩ := joint ⟨m, p.isPrime⟩
  let := affAlg (baseMap (f i))
  let R := X.base.unop
  let A := (Y i).base.unop
  have l : m.map (algebraMap R A) ≤ y.asIdeal :=
    Ideal.map_le_iff_le_comap.mpr ((congrArg PrimeSpectrum.asIdeal e).symm.le)
  have : Module.Flat R A := (flat i).flat
  have : Algebra.FinitePresentation R A := fp i
  have : Infinite (R ⧸ m) := Infinite.of_injective _ (algebraMap k (R ⧸ m)).injective
  obtain ⟨x, n, h⟩ := spark (lt_of_le_of_lt l (lt_top_iff_ne_top.mpr y.isPrime.ne_top)).ne
  exact ⟨x, n, fun _ g u =>
    flared (flat i).cartesian (Sieve.ofArrows_mk Y f i) (h (C g) u)⟩

/-- Vertical topology = fppf. Applies in particular to a prestack given as
a category fibered in groupoids and defining a stack via presentation. -/
public theorem mem_iff_fppf (S : Sieve X) :
    S ∈ D.J X ↔ ∃ (ι : Type) (_ : Finite ι) (Y : ι → D.Test) (f : ∀ i, Y i ⟶ X),
      (∀ i, VFlat (f i)) ∧
      (∀ i, (coeff (baseMap (f i))).toRingHom.FinitePresentation) ∧
      Joint (fun i => baseMap (f i)) ∧
      ∀ i, S (f i) := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := has_fp_cover h
    exact ⟨_, c.finite, c.Y, c.f, c.vflat, fun i => (hc i).2, c.covering.joint,
      fun i => (hc i).1⟩
  · rintro ⟨_, _, _, _, h, p, j, s⟩
    exact (covering_fppf h p j).sieve s

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
