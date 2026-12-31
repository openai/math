module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Infra
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Roam
public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Price
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Sharp

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices.Separate
public import OAI.NumberTheory.Langlands.FundamentalCurve.SparkShift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns
public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Lab.Transfer

/-!
# A trip to measured prices over an element of a column ring
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes

open CategoryTheory FundamentalCurve Pairing Measured

variable {k : Type} [Field k] {K : Kit k} {n : ℕ} (X : Axes K n)

variable {B : CommAlgCat.{0} k} (a : B →ₐ[k] X.d.R)

/-- Laboratory prices along sparse descents. -/
structure Trip where
  R : CommAlgCat.{0} k
  e : B ⟶ R
  unit x : IsUnit (a x) → IsUnit (e x)
  many : Trop.ManyUnits k R
  G : Type
  S : Grove R G
  rt : G
  run : G → R →ₐ[k] X.d.R
  heat : GoodHeat S (fun g => X.price (run g))
  size g x : S.size g x = X.s.rank (run g x)
  rat g x : X.s.rat (run g x)
  roam g : X.F.Roam X.s a ((run g).comp e.hom)
  meet g x y (hx : IsUnit (a x)) (hy : IsUnit (a y)) :
    X.F.Apart X.s hx.unit hy.unit →
    X.price (run g) (Trop.pair k (e x) ⊓ Trop.pair k (e y)) ≤ 0

variable {X a}

/-- Laboratory of a trip. -/
def Trip.L (t : X.Trip a) : Lab t.R t.G where
  S := t.S
  rt := t.rt
  a g := X.price (t.run g)
  heat := t.heat
  many := t.many

variable [Forms.Points k] {m : Metering K} (i : X.Infra m)
include i

private lemma extend (hr : ∀ x, X.s.rat (a x)) :
    ∃ C : CommAlgCat.{0} k, ∃ f : B ⟶ C, ∃ b : C →ₐ[k] X.d.R,
      b.comp f.hom = a ∧ (∀ x, X.s.rat (b x)) ∧
      (∀ x, IsUnit (a x) → IsUnit (f x)) ∧ Trop.ManyUnits k C := by
  have := i.law.regular
  let r := Reading.fixed a
  have ok : r.OK X.meter := Reading.ok_fixed hr
  exact ⟨.of k r.Local, CommAlgCat.ofHom r.inc, r.localize.eval 0,
    AlgHom.ext (Reading.localize_inc 0), ok.localize.rat 0,
    fun _ h => r.inc_isUnit_iff _ |>.mpr (fun _ => h), ok.manyUnits⟩

theorem Infra.trips (hr : ∀ x, X.s.rat (a x)) :
    ∃ p : PrimeSpectrum B,
      ∀ z ∉ p.asIdeal, ∃ t : X.Trip a, IsUnit (t.e z) := by
  have := i.law.laws
  have := i.law.play
  have := i.law.regular
  have := i.law.carries

  obtain ⟨C,f,b,rfl,hb,hu,_⟩ := extend i hr
  obtain ⟨p,hp,h⟩ := Wires.Frame.exists_roam_prime i.law.good i.kerSplit i.splittable hb
  refine ⟨PrimeSpectrum.comap f.hom ⟨p,hp⟩,fun z hz => ?_⟩
  obtain ⟨c,hc,hz⟩ := h (f z) hz

  obtain ⟨R,g,d,rfl,hd,hg,many⟩ := extend i hc.rat
  obtain ⟨G,rt,S,run,_,W,sz,_,heat⟩ :=
    Wires.Frame.exists_roam_heat i.law.good i.kerSplit i.splittable i.heats hd
  have L j := hc.trans ((W j).comp g.hom)
  refine ⟨⟨R, f ≫ g, fun x hx => (hu x hx).map g.hom, many, G,S,rt,run,heat,sz,
    fun j => (W j).rat, fun j => (L j).comp f.hom, ?_⟩, hg _ hz⟩

  intro j x y hx hy ap
  have e x hx : Units.map b (hu x hx).unit = hx.unit := Units.ext rfl
  rw [← e, ← e] at ap
  exact Wires.Frame.Apart.meet (W j).rat (u := Units.map g.hom.toMonoidHom (hu x hx).unit)
    (v := Units.map g.hom.toMonoidHom (hu y hy).unit) ((L j).apart _ _ ap)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes

/-! ## Sharp units from fresh sparks -/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes

open CategoryTheory FundamentalCurve Pairing Measured

variable {k : Type} [Field k] {K : Kit k} {n : ℕ} (X : Axes K n)

open Trop

variable {B : CommAlgCat.{0} k} (b : B →ₐ[k] BG K n)
  (hb : ∀ x, ∃ y, b y = (K.g.stage _).toBackdrop x)
  {I J : Finset K.g.pool.I}

/-- Reads a supported pair of mutual inverses. -/
def Signed (I : Finset K.g.pool.I) (x : B) : Prop :=
  ∃ h : IsUnit (X.read (b x)),
    X.Reads I h.unit ∧ X.Reads I (h.unit⁻¹ : X.d.Rˣ)

lemma signed_of {x : B}
    (h : (b x).val ∈ (K.g.stage _).bg I ∧
      ∃ z ∈ (K.g.stage _).bg I, (b x).val * z = 1 ∧ z * (b x).val = 1) :
    X.Signed b I x := by
  obtain ⟨hx,z,hz,h₁,h₂⟩ := h
  let u : (BG K n)ˣ := ⟨_, ⟨z,_,hz⟩,Subtype.ext h₁,Subtype.ext h₂⟩
  let v := Units.map X.read.toMonoidHom u
  refine ⟨v.isUnit, ⟨_,hx,rfl⟩, ?_⟩
  change X.Reads I (v.isUnit.unit⁻¹ : X.d.Rˣ)
  rw [show v.isUnit.unit = v from Units.ext rfl]
  exact ⟨u.inv,hz,rfl⟩

variable [NeZero n] (v : K.Valid)
  [K.g.model.Pencils] (hd : K.g.model.HasDiffuse K.s)
include hb v hd

lemma signed_diff {x : B} (d : Disjoint I J)
    (hx : (b x).val ∈ (K.g.stage _).bg I) :
    ∃ I', Disjoint I' J ∧
      ∃ y z, X.Signed b I' y ∧ X.Signed b I' z ∧ x = y - z := by
  classical
  have := v.play
  have : NeZero (K.ord n).c.n := ‹NeZero n›
  obtain ⟨j,hj,w,hw⟩ := v.op.spark (K.ord n).c hd _
    (Shadow.Pool.finite_small (I ∪ J))
  obtain ⟨hi,hj⟩ : j ∉ I ∧ j ∉ J := by simpa using hj
  obtain ⟨z,rfl'⟩ := hb w
  refine ⟨insert j I,Finset.disjoint_insert_left.mpr ⟨hj,d⟩,x+z,z,?_,?_,(add_sub_cancel_right ..).symm⟩
  · apply signed_of; rw [map_add,rfl']
    exact hw.bg_add v.op (Finset.subset_insert ..) (Finset.mem_insert_self ..) hi hx
  · apply signed_of; rw [rfl']
    simpa only [zero_add] using! hw.bg_add v.op (Finset.subset_insert ..)
      (Finset.mem_insert_self ..) hi (zero_mem _)

variable {X b}

omit hb v hd in
private lemma four {R : CommAlgCat.{0} k} (w : Price k R) (f : B →ₐ[k] R)
    {C D : B → Prop}
    (h : ∀ a b, C a → D b → w (pair k (f a) ⊓ pair k (f b)) ≤ 0)
    {x x' y y'} (hx : C x) (hx' : C x') (hy : D y) (hy' : D y') :
    w (pair k (f (x-x')) ⊓ pair k (f (y-y'))) ≤ 0 := by
  let q a b := w (pair k (f a) ⊓ pair k (f b)) ≤ 0
  have sw {a b} : q a b → q b a := by unfold q; rw [inf_comm]; exact id
  have diff {a b c} (i : q a c) (j : q b c) : q (a-b) c := by
    unfold q
    simp only [sub_eq_add_neg,map_add,map_neg]
    apply le_trans (w.mono (inf_le_inf (pair_add_le ..) le_rfl))
    rw [pair_neg]
    apply le_trans (w.mono (TilePrices.meet_sum_le (pair_nonneg ..)
      (pair_nonneg ..) (pair_nonneg ..)))
    rw [map_add]
    exact add_nonpos i j
  exact sw (diff (sw (diff (h _ _ hx hy) (h _ _ hx' hy)))
    (sw (diff (h _ _ hx hy') (h _ _ hx' hy'))))

lemma Trip.meet_raw (hs : X.Separates) (t : X.Trip (X.read.comp b))
    (d : Disjoint I J)
    {x y : B} (hx : (b x).val ∈ (K.g.stage _).bg I) (hy : (b y).val ∈ (K.g.stage _).bg J)
    (g) : t.L.a g (pair k (t.e x) ⊓ pair k (t.e y)) ≤ 0 := by
  obtain ⟨_,d,_,_,a₁,a₂,rfl⟩ := X.signed_diff _ hb v hd d hx
  obtain ⟨_,d,_,_,b₁,b₂,rfl⟩ := X.signed_diff _ hb v hd d.symm hy
  exact four _ t.e.hom (fun a c ⟨u,p,p'⟩ ⟨w,r,r'⟩ =>
    t.meet g a c u w (hs d.symm p p' r r')) a₁ a₂ b₁ b₂

omit hb v hd in
lemma meet_transfer {R : CommAlgCat.{0} k} {G : Type} {L : Lab R G}
    (M : L.Measurement) {x y}
    (h : ∀ g, L.a g (pair k x ⊓ pair k y) ≤ 0) :
    M.T.val ⊤ (pair k (M.A.inc ⊤ x) ⊓ pair k (M.A.inc ⊤ y)) ≤ 0 := by
  have g := (M.price_expect ⊤ _).mono (M.m.expect_const _ 0) (fun g _ => h g)
  unfold Atlas.sendT at g
  rw [Trop.map_inf,map_pair,map_pair,mul_zero] at g
  exact g

end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes
