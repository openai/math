module

public import OAI.NumberTheory.Vojta.Geometry.Height.WeilHeight
public import OAI.NumberTheory.Vojta.Geometry.LineBundle.Positivity
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs

/-! Properties of height definitions used elsewhere. -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry

theorem IsCenter.map {X Y : Scheme.{0}} {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {x : ∀ i, X.pt (F i)} {v : ∀ i, Place (F i)} {c : X} (h : IsCenter u x v c) (f : X ⟶ Y) :
    IsCenter u (fun i => f.pt (x i)) v (f c) where
  support := (f.continuous.tendsto _).comp h.support
  upper hs := by simpa only [Scheme.pt.eval_pt] using h.upper (hs.map f c)
  unit_iff hs := by
    simpa only [Scheme.Hom.rawMap_apply, Scheme.pt.eval_pt, isUnit_map_iff]
      using h.unit_iff (hs.map f c)

/-- Existence, uniqueness and specialization criterion. -/
structure CenterSpec : Prop where
  exists_center {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProper π]
    {ι : Type} (u : Ultrafilter ι) {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (x : ∀ i, X.pt (F i)) (v : ∀ i, Place (F i)) :
    ∃ c, IsCenter u x v c
  specializes {X : Scheme.{0}} [X.IsSeparated]
    {ι : Type} {u : Ultrafilter ι} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {x : ∀ i, X.pt (F i)} {v : ∀ i, Place (F i)}
    {c d : X} (h : IsCenter u x v c)
    (hd : Tendsto (fun i => (x i).support) u (𝓝 d))
    (hb : ∀ {s : X.Raw} (_ : X.RegAt d s), ∃ C : PlaceBound,
      ∀ᶠ i in u, (v i).abv ((x i).eval s) ≤ Real.exp (C (v i).base)) :
    c ⤳ d

lemma CenterSpec.unique (S : CenterSpec) {X : Scheme.{0}} [X.IsSeparated]
    {ι : Type} {u : Ultrafilter ι} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {x : ∀ i, X.pt (F i)} {v : ∀ i, Place (F i)}
    {c d : X} (hc : IsCenter u x v c) (hd : IsCenter u x v d) : c = d :=
  ((S.specializes hc hd.support hd.upper).antisymm
    (S.specializes hd hc.support hc.upper)).eq

/-- Weil height properties. -/
structure HeightSpec : Prop extends CenterSpec where
  finite_price {X : Scheme.{0}} {L : X.Line} (m : HeightMetric L)
    {F : Type} [Field F] [NumberField F] (x : X.pt F) :
    Function.HasFiniteSupport (m.price x)
  one {X : Scheme.{0}} : IsWeil (1 : X.Line) (fun _ => 0)
  iso {X : Scheme.{0}} {L M : X.Line} {h : X → ℝ} (hh : IsWeil L h)
    (e : L.Isomorphic M) : IsWeil M h
  mul {X : Scheme.{0}} {L M : X.Line} {h g : X → ℝ} (hh : IsWeil L h) (hg : IsWeil M g) :
    IsWeil (L * M) (fun x => h x + g x)
  div {X : Scheme.{0}} {L M : X.Line} {h g : X → ℝ} (hh : IsWeil L h) (hg : IsWeil M g) :
    IsWeil (L / M) (fun x => h x - g x)
  pow {X : Scheme.{0}} {L : X.Line} {h : X → ℝ} (hh : IsWeil L h) (n : ℕ) :
    IsWeil (L ^ n) (fun x => n * h x)
  pull {X Y : Scheme.{0}} {L : Y.Line} {h : Y → ℝ} (hh : IsWeil L h) (f : X ⟶ Y) :
    IsWeil (f.lineMap L) (fun x => h (f x))
  exists_height {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    [IsIntegral X] (π : X ⟶ Sp K) [IsProper π] (L : X.Line) : ∃ h, IsWeil L h
  lower {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProper π] {L : X.Line} {h : X → ℝ} (hh : IsWeil L h)
    {s : X.Raw} (hs : L.Reg s) :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
      IsUnit (s x.support) → C ≤ h x.support
  lower_big {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Sp K) [IsProper π] {L : X.Line} {h : X → ℝ} (hh : IsWeil L h) (hL : Big L) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ C : ℝ,
      ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F), x.support ∉ Z → C ≤ h x.support
  eval_big {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Sp K) [IsProper π] {L : X.Line} {h : X → ℝ} (hh : IsWeil L h) (hL : Big L)
    {s : X.Raw} (hs : X.RegAt (genericPoint X) s) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ (n : ℕ) (_ : 0 < n) (C : ℝ),
      ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
        x.support ∉ Z → height (x.eval s) ≤ n * h x.support + C
  northcott {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProper π] {L : X.Line} {h : X → ℝ} (hh : IsWeil L h) (hL : L.IsAmple)
    {F : Type} [Field F] [NumberField F] (C : ℝ) :
    {x : X.pt F | h x.support ≤ C}.Finite

end OAI.NumberTheory.Vojta.Geometry
