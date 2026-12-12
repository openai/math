module

public import OAI.NumberTheory.Transcendence.Geo.Log.Compact
public import OAI.NumberTheory.Transcendence.Geo.Along.Naive
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohOps
public import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSCalculus
public import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSSpec

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.IVHS

open AlgebraicGeometry CategoryTheory
open Function

attribute [local irreducible] DiffSpace.derived DiffSpace.derivedF DiffSpace.incF
attribute [local irreducible] LogFam.space LogFam.Map.space LogFam.spaceScalar

section Wrappers

variable {K L : Type} [CommRing K] [CommRing L]

open DiffSpace

/-- Cohomology of a differential space theory. -/
def M (T : Theory) (X : SchFT K) (n : ℤ) : Type :=
  (((Geo.naive T K).obj (.op X)).H n : Type)

open LogSch

abbrev lg (X : SchFT K) := (LogFam.ofSFT (Sp K)).obj X

variable {X : SchFT K} {Y : SchFT L} {σ : K →+* L}

def lgMap (c : SFT.Cart (Sp.map σ) Y X) :
    (lg Y).Map (lg X) (unitsMap (Sp.map σ)) :=
  ⟨unitsMap c.hom, toUnits_ext c.over⟩

lemma lgMap_bc (c : SFT.Cart (Sp.map σ) Y X) : (lgMap c).IsBC :=
  ⟨unitsMap_strict _, unitsMap_strict _, c.pb⟩

namespace M

variable (T : Theory)

instance (X : SchFT K) (n : ℤ) : AddCommGroup (M T X n) := by unfold M; infer_instance
instance (X : SchFT K) (n : ℤ) : Module K (M T X n) :=
  (inferInstance : Module K (((Geo.naive T K).obj (.op X)).H n))

def single (X : SchFT K) (n : ℤ) :
    ((Cell.single X).coh (Geo.naive T K)).H n ≃ₗ[K] M T X n :=
  { Cx.isoHEquiv (Cell.cohSingleIso (Geo.naive T K) X) n with
    map_smul' := (Cell.cohSingleIso_linear _ K X).H_smul }

def sp (c : SFT.Cart (Sp.map σ) Y X) (n : ℤ) :
    M T X n →ₛₗ[σ] M T Y n :=
  letI := T.scalar ((lg X).spaceScalar (spScalars K))
  letI := T.scalar ((lg Y).spaceScalar (spScalars L))
  (T.map (lgMap c).space).HSemilinear
    (T.semi ((lgMap c).spaceScalar_maps σ (unitsMap_mapSec σ))) n

lemma sp_apply (c : SFT.Cart (Sp.map σ) Y X) (n : ℤ) (x) :
    sp T c n x = (T.map (lgMap c).space).H n x := rfl

lemma single_apply (X : SchFT K) (n : ℤ) (x) :
    single T X n x = (Cell.cohSingleIso (Geo.naive T K) X).hom.H n x := rfl

variable {T} {T' : Theory}

def map (f : TheoryMap T T') (X : SchFT K) (n : ℤ) :
    M T X n →ₗ[K] M T' X n :=
  ((Geo.naiveMap f K).app (.op X)).HLinear (Geo.naiveMap_linear f _) n

lemma map_apply (f : TheoryMap T T') (X : SchFT K) (n : ℤ) (x) :
    map f X n x = (f.obj (lg X).space).H n x := rfl

lemma single_map (f : TheoryMap T T') (X : SchFT K) (n : ℤ) (x) :
    single T' X n (((Cell.single X).cohNat (Geo.naiveMap f K)).H n x) =
      map f X n (single T X n x) :=
  Cx.square_H_apply (Cell.cohSingleIso_nat _ (Geo.naiveMap f K) X) x

lemma sp_map (f : TheoryMap T T') (c : SFT.Cart (Sp.map σ) Y X) (n : ℤ) (x) :
    sp T' c n (map f X n x) = map f Y n (sp T c n x) :=
  Cx.square_H_apply (f.naturality (lgMap c).space) x

end M

abbrev Full := M (K := K) derived
abbrev Cut (p : ℤ) := M (K := K) (derivedF p)

def Full.single (X : SchFT K) (n : ℤ) :
    (Cell.single X).HN n ≃ₗ[K] Full X n := M.single _ _ _

abbrev Full.sp (c : SFT.Cart (Sp.map σ) Y X) := M.sp derived c
abbrev Cut.sp (p : ℤ) (c : SFT.Cart (Sp.map σ) Y X) := M.sp (derivedF p) c

def inc (p : ℤ) (X : SchFT K) (n : ℤ) :
    Cut p X n →ₗ[K] Full X n := M.map (incF p) X n

lemma inc_sp (p : ℤ) (c : SFT.Cart (Sp.map σ) Y X) (n : ℤ) (x) :
    inc p Y n (Cut.sp p c n x) = Full.sp c n (inc p X n x) :=
  (M.sp_map _ _ _ _).symm

def imageF (p : ℤ) (X : SchFT K) (n : ℤ) : Set (Full X n) := Set.range (inc p X n)

def Strict (X : SchFT K) : Prop := ∀ p n, Injective (inc p X n)

end Wrappers

open VHS Filter Topology

attribute [local irreducible] M M.map M.sp M.single inc

/-! ## Inputs -/

abbrev Period :=
  (Y : SchFT ℂ) → (n : ℤ) → Full Y n →ₗ[ℂ] (Cell.single Y).HB (Sp.pt (.id ℂ)) ℂ n

/-- Comparison with Hodge filtration on a smooth projective fiber. -/
structure BaseHodge (ϕ : SingleFil) (per : Period) (Y : SchFT ℂ) : Prop where
  strict : Strict Y
  bijective (n) : Bijective (per Y n)
  mem (p n x) : per Y n x ∈ ϕ Y n p ↔ x ∈ imageF p Y n

variable {P : Param}

/-- Cartesian specialization at a point of our line. -/
abbrev FiberMap {z : ℂ} (gz : P.Good z) (Y : SchFT ℂ) (X : SchFT P.R) :=
  SFT.Cart (Sp.map (P.ev z gz)) Y X

/-- Finiteness, right-exact specialization in the free case,
and always the left part of UCT. -/
structure BaseChange (T : DiffSpace.Theory) (P : Param) (X : SchFT P.R) : Prop where
  finite (n : ℤ) : Module.Finite P.R (M T X n)
  sp (free : ∀ n, Module.Free P.R (M T X n))
    {z : ℂ} {gz : P.Good z} {Y : SchFT ℂ}
    (c : FiberMap gz Y X) (n : ℤ) :
    IsBC (P.ev z gz) (M.sp T c n)
  divisible {z : ℂ} {gz : P.Good z} {Y : SchFT ℂ}
    (c : FiberMap gz Y X) (n : ℤ) (x) :
    M.sp T c n x = 0 → ∃ y, P.delta z • y = x

abbrev Op (P : Param) (X : SchFT P.R) :=
  (n : ℤ) → Full X n →+ Full X n

variable {X : SchFT P.R}

/-- Filtered equations and the lifting criterion for a connection. -/
structure Differential (d : Op P X) : Prop where
  leibniz (n) : Leibniz P (d n)
  transverse (p n) : Set.MapsTo (d n) (imageF p X n) (imageF (p-1) X n)
  lifts {Y : SchFT ℂ} (c : FiberMap P.good_zero Y X)
    (strict : Strict Y) (n : ℤ)
    (surj : ∀ p, Surjective (Cut.sp p c n))
    (ker : ∀ p x, Cut.sp p c n x = 0 → ∃ y, P.t • y = x)
    (vanish : ∀ p, ∀ x ∈ imageF p X n, Full.sp c n (d n x) ∈ imageF p Y n) :
    LiftsForms n (Param.incl c)

/-- Analytic horizontal expansions for classes from the total space.
The horizontal equation specializes to a componentwise equation at 0. -/
structure Disk (per : Period) (d : Op P X) : Prop where
  solve (n : ℤ) {U : Set ℂ} (nb : U ∈ 𝓝 (0 : ℂ)) (h : ∀ z ∈ U, P.Good z)
    (x : (Cell.single X).probeB (P.probe U h) ℂ n)
    {ι : Type} [Fintype ι] (e : Module.Basis ι P.R (Full X n)) :
    ∃ g : ι → ℂ → ℂ,
      (∀ i, AnalyticAt ℂ (g i) 0) ∧
      (∀ i, deriv (g i) 0 +
        ∑ j, P.ev 0 P.good_zero (e.repr (d n (e j)) i) * g j 0 = 0) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ (hz : z ∈ U) {Y : SchFT ℂ}
        (c : FiberMap (h z hz) Y X),
        per Y n (∑ i, g i z • Full.sp c n (e i)) = evalFiber h hz c x

/-- Summary of inputs on the family, including all fibers. -/
structure Good (ϕ : SingleFil) (per : Period) (d : Op P X) : Prop where
  hodge {z : ℂ} {gz : P.Good z} {Y : SchFT ℂ}
    (c : FiberMap gz Y X) : BaseHodge ϕ per Y
  full : BaseChange DiffSpace.derived P X
  cut (p : ℤ) : BaseChange (DiffSpace.derivedF p) P X
  diff : Differential d
  disk : Disk per d

/-! ## Analytic argument assembly -/

namespace Good

variable {ϕ : SingleFil} {per : Period} {d : Op P X}
  (g : Good ϕ per d)
include g

lemma free (n) : Module.Free P.R (Full X n) :=
  letI := g.full.finite n
  (g.diff.leibniz n).free

lemma free_cut (p n) : Module.Free P.R (Cut p X n) := by
  have := (g.cut p).finite n
  have := g.free n
  apply free_of_divisible_ker (inc p X n)
  intro z gz x hx
  let c := X.cart (Sp.map (P.ev z gz))
  apply (g.cut p).divisible c
  apply (g.hodge c).strict p n
  rw [inc_sp, hx, map_zero, map_zero]

variable {n : ℤ} {U : Set ℂ} {h : ∀ z ∈ U, P.Good z}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {b : V →ₗ[ℂ] (Cell.single X).probeB (P.probe U h) ℂ n}
  {F : ℂ → Fil V}

section
variable {z : ℂ} {hz : z ∈ U} {Y : SchFT ℂ}
  {c : FiberMap (h z hz) Y X}
  (m : Marked ϕ h b (F z) hz c)

/-- Identify the special fiber by comparison and marking. -/
def ident : Full Y n ≃ₗ[ℂ] V :=
  (LinearEquiv.ofBijective _ ((g.hodge c).bijective n)).trans
    (LinearEquiv.ofBijective _ m.bijective).symm

lemma ident_spec (x) :
    evalFiber h hz c (b (g.ident m x)) = per Y n x :=
  (LinearEquiv.ofBijective _ m.bijective).apply_symm_apply _

lemma ident_mem (p x) :
    g.ident m x ∈ F z p ↔ x ∈ imageF p Y n := by
  rw [m.flag, g.ident_spec, (g.hodge c).mem]

def eval (x : Full X n) : V := g.ident m (Full.sp c n x)

lemma bc : IsBC (P.ev z (h z hz)) (g.eval m) :=
  (IsBC.of_bijective (g.ident m).toLinearMap surjective_id
    (g.ident m).bijective).comp (g.full.sp g.free c n)

lemma realizes (p) :
    Realizes (imageF p X n) (Module.finrank P.R (Cut p X n)) (F z p) (g.eval m) := by
  have := g.free_cut p n
  apply Realizes.of_isBC _ _ (inc p X n) ((g.ident m).toLinearMap.comp (inc p Y n))
    ((g.cut p).sp (g.free_cut p) c n)
  · intro x
    unfold eval
    rw [← inc_sp]
    rfl
  · exact (g.ident m).injective.comp ((g.hodge c).strict p n)
  · intro v
    obtain ⟨x, rfl⟩ := (g.ident m).surjective v
    simp only [g.ident_mem, imageF, Set.mem_range, LinearMap.comp_apply,
      LinearEquiv.coe_coe, EmbeddingLike.apply_eq_iff_eq]
end

def Allowed (b : V →ₗ[ℂ] (Cell.single X).probeB (P.probe U h) ℂ n)
    (F : ℂ → Fil V) (z : ℂ) (f : Full X n → V) : Prop :=
  ∃ (hz : z ∈ U) (Y : SchFT ℂ) (c : FiberMap (h z hz) Y X) (m : Marked ϕ h b (F z) hz c), f = g.eval m

variable (nb : U ∈ 𝓝 (0 : ℂ))
  {Y : SchFT ℂ} {c : FiberMap P.good_zero Y X}

lemma variation (m : Marked ϕ h b (F 0) (mem_of_mem_nhds nb) c)
    (near : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ hz : z ∈ U, ∃ (Y' : SchFT ℂ)
      (c' : FiberMap (h z hz) Y' X), Marked ϕ h b (F z) hz c') :
    Horizontal F 0 ∧ (1 ∈ invisible F 0 →
      ∀ p, ∀ x ∈ imageF p X n, g.eval m (d n x) ∈ F 0 p) := by
  have := g.full.finite n
  have := g.free n
  let e := Module.finBasis P.R (Full X n)
  apply criterion (g.diff.leibniz n) _ (fun p => Module.finrank P.R (Cut p X n))
    (fun p => g.diff.transverse p n) e F (g.Allowed b F)
  · filter_upwards [nb, near] with z hz hz'
    obtain ⟨Y', c', m'⟩ := hz' hz
    exact ⟨_, hz, Y', c', m', rfl⟩
  · exact ⟨_, Y, c, m, rfl⟩
  · rintro z _ ⟨hz, Y', c', m', rfl⟩
    rw [P.σ_of_good (h z hz)]
    exact g.bc m'
  · rintro z _ ⟨hz, Y', c', m', rfl⟩
    exact g.realizes m'
  · intro v
    obtain ⟨a, ha, hd, hv⟩ := g.disk.solve n nb h (b v) e
    refine ⟨a, ha, ?_, ?_⟩
    · filter_upwards [hv] with z hz'
      rintro _ ⟨hz, Y', c', m', rfl⟩
      unfold eval
      simp only [← map_smul (g.ident m'), ← map_sum]
      apply m'.bijective.injective
      exact (g.ident_spec m' _).trans (hz' hz c')
    · have expand (x : Full X n) : g.eval m x =
          ∑ i, P.ev 0 P.good_zero (e.repr x i) • g.eval m (e i) := by
        conv => lhs; rw [← e.sum_repr x]
        simp only [eval, map_sum, LinearMap.map_smulₛₗ, map_smul]
      rw [Finset.sum_add_distrib, add_comm]
      simp_rw [expand (d n _), Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      simp_rw [mul_comm (a _ 0), ← Finset.sum_smul]
      rw [← add_smul, hd, zero_smul]

end Good

theorem reduction.{u} (ϕ : SingleFil) (per : Period)
    (inputs : ∀ (P : Param) (X : SchFT P.R),
      Smooth X.π → IsProjective X.π → ∃ d : Op P X, Good ϕ per d) :
    LineVariation.{u} ϕ := by
  constructor
  intro P X sm pr n U nb h V _ _ _ b F Y c cen near
  obtain ⟨d, g⟩ := inputs P X sm pr
  obtain ⟨hor, inv⟩ := g.variation nb cen near
  refine ⟨hor, fun invisible => ?_⟩
  apply g.diff.lifts c (g.hodge c).strict
  · exact fun p => ((g.cut p).sp (g.free_cut p) c n).surjective
      (fun z => ⟨_, P.ev_const 0 P.good_zero z⟩)
  · intro p x hx
    simpa only [Param.delta, map_zero, sub_zero] using (g.cut p).divisible c n x hx
  · exact fun p x hx => (g.ident_mem cen p _).mp (inv invisible p x hx)

end OAI.NumberTheory.Transcendence.MumfordTate.H.IVHS
