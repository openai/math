module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Line
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.DeRhamFrame
public import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps
public import OAI.NumberTheory.Transcendence.Geo.Log.EvalSpec
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod

import OAI.NumberTheory.Transcendence.Geo.Log.VB
import OAI.NumberTheory.Transcendence.Geo.Along.RBC
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameBase
import OAI.NumberTheory.Transcendence.LinearAlgebra.SpanMap
import OAI.NumberTheory.Transcendence.Deep.Frob.BaseChange
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.BettiCompatibility

/-!
# Fiber readings

Framed readings are equivalent over all models of a fiber.

This file establishes:

* `Reading` iff `Reads`, verbatim
* frames and readings thru base-change
* constructing readings of coherent families
* constant family readings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin

open CategoryTheory AlgebraicGeometry Matrix Module Marked

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {K k l : Type} [Field K] [Field k] [Field l]
variable {d : ℕ} {i : ℤ}
variable {n m : Type}

lemma forms_of_bc {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module l N]
    {σ : k →+* l} {f : M → N} (h : IsBC σ f) {x : n → M} (hx : FormsBasis l (f ∘ x)) :
    FormsBasis k x := by
  have hi := (h.linearIndependent_comp_iff x).mp hx.linearIndependent
  have hs : ⊤ ≤ Submodule.span k (Set.range x) := by
    intro y _
    rw [← h.apply_mem_span_image_iff, ← Set.range_comp, hx.span]
    exact trivial
  exact ⟨Basis.mk hi hs, Basis.coe_mk _ _⟩

section

variable [DecidableEq n] [Fintype n]

/-- Local period validity, with scalar. -/
def ValidAt (X : Cell (SchFT k)) (s : k →+* ℂ) (e : n → X.HD i)
    (a : ℂ) (p : GL n ℂ) : Prop :=
  ∃ r : X.Frames s i n, (∀ j, e j = r.d j) ∧ p.val = a • r.period.val

namespace ValidAt

variable {X : Cell (SchFT k)} {s : k →+* ℂ} {e : n → X.HD i} {a : ℂ} {p : GL n ℂ}

lemma forms (h : ValidAt X s e a p) : FormsBasis k e := by
  obtain ⟨r, h, -⟩ := h
  exact ⟨r.d, (funext h).symm⟩

variable [Geo.Comparison]

lemma existence (hs : FormsBasis k e) (s : k →+* ℂ) (ha : a ≠ 0) :
    ∃ p, ValidAt X s e a p := by
  obtain ⟨e, rfl⟩ := hs
  let r := Cell.Frames.ofD s e
  let p := Units.mk0 a ha • r.period
  exact ⟨p, r, fun _ => rfl, rfl⟩

lemma same {p' : GL n ℂ} (h : ValidAt X s e a p) (h' : ValidAt X s e a p') :
    SameBetti p p' := by
  obtain ⟨r, er, hp⟩ := h
  obtain ⟨r', er', hp'⟩ := h'
  have eq : r'.d = r.d := DFunLike.coe_injective ((funext er').symm.trans (funext er))
  apply SameBetti.of_matrix (r.b.toMatrix r'.b)
  rw [hp, hp', smul_mul_assoc, ← r'.period_change r, eq, Basis.toMatrix_self]
  simp

lemma along_iff {u : k →+* l} {t : l →+* ℂ}
    {Y : Cell (SchFT l)} {f : Cell.Along Y X (Sp.map u)} (hf : f.IsCart) (ht : t.comp u = s) :
    ValidAt X s e a p ↔ ValidAt Y t (f.pullD i ∘ e) a p := by
  constructor
  · rintro ⟨r, er, hp⟩
    exact ⟨r.along hf ht, fun j => by rw [Cell.Frames.along_d, ← er]; rfl,
      by rw [Cell.Frames.along_period]; exact hp⟩
  · intro hy
    obtain ⟨e, rfl⟩ := forms_of_bc (hf.isBC_pullD t i) hy.forms
    obtain ⟨r, er, hp⟩ := hy
    let g := hf.pullBEquiv ℚ i (Geo.hol_pt_comp ht)
    let r' : X.Frames s i n := ⟨r.b.map g.symm, e⟩
    refine ⟨r', fun _ => rfl, ?_⟩
    have eq : r'.along hf ht = r := by
      apply Cell.Frames.ext
      · apply DFunLike.ext; intro j
        rw [Cell.Frames.along_b]
        exact (congrArg g (Basis.map_apply ..)).trans (g.apply_symm_apply _)
      · apply DFunLike.ext; intro j
        rw [Cell.Frames.along_d]
        exact er j
    rw [← r'.along_period hf ht, eq, hp]

end ValidAt

end

section
variable {X : Cell (SchFT A)} {ρ : A →+* k}

/-- Fiber specialization. -/
abbrev spec (x : Fiber X ρ) (i : ℤ) :=
  (x.cell.fromN i).comp (x.π.pullN i)

lemma spec_comp {u : k →+* l} (x : Fiber X ρ) (x' : Fiber x.cell u) (m : X.HN i) :
    spec (x.comp x') i m = x'.π.pullD i (spec x i m) :=
  (congrArg (x'.cell.fromN i) (x.π.pullN_comp x'.π m)).trans
    (x'.π.pullD_fromN ..).symm

variable [Geo.Comparison] [DecidableEq n] [Fintype n]

/-- The condition independent of the chosen model. -/
lemma valid_iff (e : n → X.HN i) (s : k →+* ℂ) (a : ℂ) (p : GL n ℂ)
    (x : Fiber X ρ) (y : Fiber X (s.comp ρ)) :
    ValidAt x.cell s (spec x i ∘ e) a p ↔
      ValidAt y.cell (RingHom.id _) (spec y i ∘ e) a p := by
  let x' := x.lift y s rfl
  rw [← show x.comp x' = y from x.comp'_lift y s rfl,
    show spec (x.comp x') i ∘ e = x'.π.pullD i ∘ (spec x i ∘ e)
      from funext fun _ => spec_comp ..]
  exact ValidAt.along_iff x'.cart rfl

end

/-- Single-object fiber. -/
abbrev singleFiber {X : SchFT A} {Y : SchFT B} {f : A →+* B}
    (c : SFT.Cart (Sp.map f) Y X) : Fiber (Cell.single X) f :=
  ⟨Cell.single Y, Cell.Along.singleCart c, Cell.Along.isCart_singleCart c⟩

section

variable {X : SchFT A} {Y : SchFT B} {Z : SchFT C} {f : A →+* B} {g : B →+* C}

lemma single_cartComp (c : SFT.Cart (Sp.map f) Y X) (d : SFT.Cart (Sp.map g) Z Y) :
    Cell.Along.singleCart (cartComp c d) =
    (Cell.Along.singleCart d).comp' (Cell.Along.singleCart c) _ (Sp.map_comp ..).symm := by
  unfold Cell.Along.singleCart
  rw [Cell.Along.single_comp']
  simp [cartComp]

abbrev cartPull (c : SFT.Cart (Sp.map f) Y X) (i : ℤ) :=
  (Cell.Along.singleCart c).pullN i

lemma cartPull_comp (c : SFT.Cart (Sp.map f) Y X) (d : SFT.Cart (Sp.map g) Z Y)
    (x : (Cell.single X).HN i) :
    cartPull (cartComp c d) i x = cartPull d i (cartPull c i x) := by
  unfold cartPull
  rw [single_cartComp, Cell.Along.pullN_comp]

lemma flat_bc [LogFam.EvalFacts] (hf : f.Flat)
    (c : SFT.Cart (Sp.map f) Y X) (i : ℤ) :
    IsBC f (cartPull c i) :=
  (singleFiber c).cart.eval_isBC_pullN hf i

end

namespace Family

variable [DecidableEq n] [Fintype n]

/-- Reading, with sections not yet assumed a basis. -/
def ReadsAll (F : Family K d) (e : n → F.DR) (P : Comparison K n) : Prop :=
  ∀ (k : Type) [Field k] (ρ : F.R →+* k)
    (Y : SchFT k) (c : SFT.Cart (Sp.map ρ) Y F.space) (s : k →+* ℂ),
    ValidAt (Cell.single Y) s (F.spD c ∘ e)
      (tatePeriod ^ d) (P ((s.comp ρ).comp (Loc.c F.D)) (s (ρ F.u)))

variable {F : Family K d} {e : n → F.DR} {P : Comparison K n}

lemma reading_iff (F : Family K d) (e : F.Frame n) (P : Comparison K n) :
    F.Reading e P ↔ F.ReadsAll e P := Iff.rfl

lemma Reading.all {e : F.Frame n} (h : F.Reading e P) : F.ReadsAll e P := h

section

variable [Geo.Comparison]

lemma readsAll_of_complex
    (h : ∀ ρ : F.R →+* ℂ, ∃ y : Fiber F.cell ρ,
      ValidAt y.cell (RingHom.id ℂ) (spec y d ∘ e)
        (tatePeriod ^ d) (P (ρ.comp (Loc.c F.D)) (ρ F.u))) :
    F.ReadsAll e P := by
  intro k _ ρ Y c s
  obtain ⟨y, hy⟩ := h (s.comp ρ)
  exact (valid_iff e s _ _ (singleFiber c) y).mpr hy

lemma ReadsAll.complex (h : F.ReadsAll e P)
    {ρ : F.R →+* ℂ} (y : Fiber F.cell ρ) :
    ValidAt y.cell (RingHom.id ℂ) (spec y d ∘ e)
      (tatePeriod ^ d) (P (ρ.comp (Loc.c F.D)) (ρ F.u)) := by
  let c := F.space.cart (Sp.map ρ)
  exact (valid_iff e (RingHom.id ℂ) _ _ (singleFiber c) y).mp (h ℂ ρ _ c _)

lemma reads_iff (F : Family qbar d) (e : n → F.DR) (P : Pack n) :
    Reads F.D F.cell d e P ↔ F.ReadsAll e P := by
  have hc (ρ : F.R →+* ℂ) :
      (ρ.comp (Loc.pol F.D)).comp Polynomial.C = ρ.comp (Loc.c F.D) :=
    RingHom.ext fun a => congrArg ρ (Loc.pol_C F.D a)
  constructor
  · intro h
    refine readsAll_of_complex fun ρ => ⟨Fiber.std F.cell ρ, ?_⟩
    rw [← hc]
    exact h ρ
  · intro h ρ
    have hh := h.complex (Fiber.std F.cell ρ)
    rw [← hc] at hh
    exact hh

lemma Reading.presented {F : Family qbar d} {e : F.Frame n} {P : Pack n}
    (h : F.Reading e P) (g : F.Good) : Presented F.D P :=
  ⟨F.nonzero, F.space, d, e, F.affine, F.sm, g, (reads_iff ..).mpr h⟩

end

section

variable {G : Family k d} {r : F.R →+* G.R}
  (c : SFT.Cart (Sp.map r) G.space F.space)
  {j : K →+* k}

lemma ReadsAll.change (h : F.ReadsAll e P) (Q : Comparison k n)
    (hq : ∀ σ : G.R →+* ℂ,
      Q (σ.comp (Loc.c G.D)) (σ G.u) =
        P ((σ.comp r).comp (Loc.c F.D)) ((σ.comp r) F.u)) :
    G.ReadsAll (F.spN c ∘ e) Q := by
  intro l _ ρ Y b s
  have eq : G.spD b ∘ (F.spN c ∘ e) = F.spD (cartComp c b) ∘ e :=
    funext fun a => congrArg ((Cell.single Y).fromN d) (cartPull_comp ..).symm
  rw [eq, ← RingHom.comp_apply, hq]
  exact h l _ Y _ s

lemma ReadsAll.change_over (h : F.ReadsAll e P) (hr : Over j r) :
    G.ReadsAll (F.spN c ∘ e) (fun σ => P (σ.comp j)) := by
  refine h.change c _ fun σ => ?_
  have eq : ((σ.comp r).comp (Loc.c F.D)) = (σ.comp (Loc.c G.D)).comp j :=
    RingHom.ext fun a => congrArg σ (hr.c a)
  rw [eq, RingHom.comp_apply, hr.u]

variable [LogFam.EvalFacts]

lemma frame_over (e : F.Frame n) (hr : Over j r) :
    ∃ e' : G.Frame n, (∀ i, e' i = F.spN c (e i)) ∧
      ∀ P, F.Reading e P → G.Reading e' (fun σ => P (σ.comp j)) := by
  obtain ⟨e', he⟩ := e.formsBasis.map_bc (flat_bc (hr.flat F.nonzero G.nonzero) c _)
  refine ⟨e', (congrFun he), fun P h => ?_⟩
  rw [reading_iff, he]
  exact h.all.change_over c hr

include c in
lemma Reading.change_over {e : F.Frame n} (h : F.Reading e P) (hr : Over j r) :
    ∃ e' : G.Frame n, G.Reading e' (fun σ => P (σ.comp j)) := by
  obtain ⟨e', _, he⟩ := frame_over c e hr
  exact ⟨e', he _ h⟩

lemma Reading.restrict {G : Family K d} {e : F.Frame n}
    (h : F.Reading e P) (g : G.Restricts F) :
    ∃ e' : G.Frame n, G.Reading e' P := by
  obtain ⟨r, hr, ⟨c⟩⟩ := g.by_some
  exact h.change_over c hr

end

lemma Reading.change_centered {G : Family k d} {r : F.R →+* G.R}
    (c : SFT.Cart (Sp.map r) G.space F.space)
    (hf : F.Framed) {j : K →+* k} {t : K} {u a : k} {e : F.Frame n}
    (h : F.Reading e P) (hr : Centered j t u a r) :
    ∃ e' : G.Frame n, G.Reading e'
      (fun σ z => P (σ.comp j) (σ (j t) + σ a * (z - σ u))) := by
  obtain ⟨e', he⟩ := e.formsBasis.map_bc (hf.universal c)
  refine ⟨e', ?_⟩
  rw [reading_iff, he]
  refine h.all.change c _ (fun σ => ?_)
  have eq : (σ.comp r).comp (Loc.c F.D) = (σ.comp (Loc.c G.D)).comp j :=
    RingHom.ext fun b => congrArg σ (hr.c b)
  rw [eq, RingHom.comp_apply σ r, hr.u, map_add, map_mul, map_sub]
  rfl

end Family

section
open LogSch LogFam

lemma smooth_flatFamily (X : SchFT A) (h : Smooth X.π) :
    ((ofSFT _).obj X).FlatFamily := by
  have : Smooth ((ofSFT _).obj X).π.hom := h
  exact ⟨inferInstance, vb_of_strict _ (unitsMap_strict _) this⟩

variable {X : Cell (SchFT A)} {σ : A →+* B}

lemma rbc [EvalFacts] (h : ∀ j, Smooth (X.X j).π) (x : Fiber X σ) :
    (x.π.pull (Geo.Nbase σ)).RBC σ :=
  x.cart.rbc_pull _ (fun _ => EvalFacts.ofSFT_rbc .all _ _ (.inr (smooth_flatFamily _ (h _))))

lemma flat_fiber [EvalFacts] (x : Fiber X σ) (h : σ.Flat) (i : ℤ) :
    IsBC σ (x.π.pullN i) :=
  x.cart.eval_isBC_pullN h i

lemma from_fiber [Geo.DRComparison] (h : ∀ j, Smooth (X.X j).π)
    {ρ : A →+* k} (x : Fiber X ρ) (s : k →+* ℂ) (i : ℤ) :
    Function.Bijective (x.cell.fromN i) :=
  x.cart.qiso_dRunit_of_cart h s i

structure Tidy (X : Cell (SchFT A)) : Prop where
  smooth (j) : Smooth (X.X j).π
  finite (i : ℤ) : Module.Finite A (X.HN i)
  free (i : ℤ) : Module.Free A (X.HN i)

namespace Tidy

lemma basis (h : Tidy X) [Nontrivial A] (i : ℤ) :
    ∃ (n : Type) (_ : Fintype n), Nonempty (Basis n A (X.HN i)) :=
  have := h.free i
  have := h.finite i
  ⟨_, inferInstance, ⟨finBasis A _⟩⟩

lemma flat (h : Tidy X) (i : ℤ) : Module.Flat A (X.HN i) :=
  have := h.free i; inferInstance

variable [EvalFacts]

lemma bc (h : Tidy X) (x : Fiber X σ) (i : ℤ) :
    IsBC σ (x.π.pullN i) :=
  (rbc h.smooth x).isBC i (.inr fun _ _ => h.flat _)

lemma bc_spec [Geo.DRComparison] (h : Tidy X)
    {ρ : A →+* k} (x : Fiber X ρ) (s : k →+* ℂ) (i : ℤ) :
    IsBC ρ (spec x i) :=
  ((IsBC.iff_bijective_id _).mpr (from_fiber h.smooth x s i)).comp (h.bc x i)

lemma framed [Geo.Comparison] {F : Family K d} (h : Tidy F.cell) :
    F.Framed where
  frame :=
    have := Loc.domain F.nonzero
    h.basis _
  universal c := h.bc (singleFiber c) d
  reading {n} _ _ e := by
    have hchoice (σ : K →+* ℂ) (z : ℂ) :
        ∃ p, ∀ ρ : F.R →+* ℂ, ρ.comp (Loc.c F.D) = σ → ρ F.u = z →
          let x := Fiber.std F.cell ρ
          ValidAt x.cell (RingHom.id _) (spec x d ∘ e) (tatePeriod ^ d) p := by
      by_cases hz : ∃ ρ : F.R →+* ℂ, ρ.comp (Loc.c F.D) = σ ∧ ρ F.u = z
      · obtain ⟨ρ, rfl, rfl⟩ := hz
        obtain ⟨p, hp⟩ := ValidAt.existence
          (e.formsBasis.map_bc (h.bc_spec (Fiber.std F.cell ρ) (RingHom.id _) d))
          (RingHom.id _) (pow_ne_zero d tatePeriod_ne_zero)
        refine ⟨p, fun ρ' hc hu => ?_⟩
        rw [Loc.ext (RingHom.congr_fun hc) hu]
        exact hp
      · exact ⟨1, fun ρ hc hu => (hz ⟨ρ, hc, hu⟩).elim⟩
    choose P hP using hchoice
    exact ⟨P, Family.readsAll_of_complex (fun ρ => ⟨_, hP _ _ ρ rfl rfl⟩)⟩

end Tidy
end

/-- Comparison function for a single affine variety, at each embedding. -/
def Fixed [DecidableEq n] [Fintype n] (X : SchFT K) (d : ℕ)
    (P : (K →+* ℂ) → GL n ℂ) : Prop :=
  ∃ e : Basis n K ((Cell.single X).HD d),
    ∀ s, ValidAt (Cell.single X) s e (tatePeriod ^ d) (P s)

namespace Fixed

variable [Geo.Comparison] [DecidableEq n] [Fintype n]
variable {X : SchFT K} {P : (K →+* ℂ) → GL n ℂ}

lemma construct (X : SchFT K) (d : ℕ) (s : K →+* ℂ) :
    ∃ (n : Type) (_ : DecidableEq n) (_ : Fintype n) (P : (K →+* ℂ) → GL n ℂ),
      Fixed X d P := by
  obtain ⟨n, ⟨r⟩⟩ := (Cell.single X).exists_frames s d
  choose P hP using fun τ =>
    ValidAt.existence r.d.formsBasis τ (pow_ne_zero d tatePeriod_ne_zero)
  exact ⟨_, _, _, P, r.d, hP⟩

lemma along {Y : SchFT k} {j : K →+* k} (c : SFT.Cart (Sp.map j) Y X)
    (s : k →+* ℂ) (hp : Fixed X d P) :
    Fixed Y d (fun σ => P (σ.comp j)) := by
  obtain ⟨e, he⟩ := hp
  obtain ⟨e', he'⟩ := e.formsBasis.map_bc ((singleFiber c).cart.isBC_pullD s _)
  refine ⟨e', fun σ => ?_⟩
  rw [he']
  exact (ValidAt.along_iff (singleFiber c).cart rfl).mp (he _)

lemma constant_reading [LogFam.EvalFacts]
    (F : Family K d) (c : SFT.Cart (Sp.map (Loc.c F.D)) F.space X)
    (s : K →+* ℂ) (hs : Smooth X.π) (hp : Fixed X d P) :
    ∃ e : F.Frame n, F.Reading e (fun σ _ => P σ) := by
  obtain ⟨e, he⟩ := hp
  let g := LinearEquiv.ofBijective _ ((Cell.single X).fromN_bijective s (fun _ => hs) d)
  let e₀ := e.map g.symm
  have hf : (Loc.c F.D).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  obtain ⟨e', he'⟩ := e₀.formsBasis.map_bc (flat_bc hf c _)
  refine ⟨e', ?_⟩
  rw [Family.reading_iff]
  intro l _ ρ Y b t
  let x := singleFiber (cartComp c b)
  have eq : F.spD b ∘ e' = x.π.pullD d ∘ e := by
    funext j
    have he₀ : (Cell.single X).fromN d (e₀ j) = e j := by
      rw [Basis.map_apply]
      exact g.apply_symm_apply _
    rw [he', Function.comp_apply, Function.comp_apply, ← he₀, x.π.pullD_fromN]
    exact congrArg ((Cell.single Y).fromN d) (cartPull_comp ..).symm
  rw [eq]
  exact (ValidAt.along_iff x.cart rfl).mp (he _)

end Fixed

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin
