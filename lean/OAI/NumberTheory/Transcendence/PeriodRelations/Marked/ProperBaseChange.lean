module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.SourceLift
import OAI.NumberTheory.Transcendence.Geo.Log.VB
import OAI.NumberTheory.Transcendence.Geo.Along.RBC
import OAI.NumberTheory.Transcendence.Geo.Cx.RBCExact
import OAI.NumberTheory.Transcendence.Geo.QC.SpreadBasis
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ResReader

/-!
# Base change for flag computations

After inverting a denominator we have base change on cohomology
of a smooth projective cell, both full and truncated.

This gives a convenient criterion to show a flag flows. Evaluate
at complex points; it's enough to represent the flag as the
range of cohomology classes from such a cell, compatibly with
some operation defined on relative cohomology.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked

open AlgebraicGeometry CategoryTheory Filter
open Cell Geo ModelQ

variable {A B : Type} [CommRing A] [CommRing B]
variable {k : Type} [Field k] [CharZero k] {M : ModelQ k}

namespace ProperFlow

variable {F : DiffSpace.Theory}

abbrev Coh (F : DiffSpace.Theory) (X : Cell (SchFT A)) (i : ℤ) :=
  (X.coh (naive F A)).H i

attribute [local implicit_reducible] SFT.baseChangeFunctor
attribute [local instance] Cx.ScalarF.comp'

def pull (F : DiffSpace.Theory)
    {X : Cell (SchFT A)} {t : A →+* B} (x : Fiber X t) (i : ℤ) :
    Coh F X i →ₛₗ[t] Coh F x.cell i :=
  (x.π.pull (naiveBase F t)).HSemilinear (x.π.pull_semilinear (naiveBase_semi F t)) i

variable {X : Cell (SchFT A)}

lemma pull_comp {t : A →+* B} (x : Fiber X t)
    {D : Type} [CommRing D] {u : B →+* D} (y : Fiber x.cell u)
    (i) (z : Coh F X i) :
    pull F (x.comp y) i z = pull F y i (pull F x i z) := by
  have p := y.π.pull_comp' x.π _ (Sp.map_comp u t).symm _ _ _ (naiveBase_comp F t u)
  have q := congrArg (fun f => f.H i z) p
  exact q.trans (by rw [Cx.Hom.comp_H]; rfl)

section
open LogFam
variable [EvalFacts]

lemma finite [IsNoetherianRing A] (hF : DiffSpace.IsDR F)
    (h : SmoothProjCell X) :
    (X.coh (naive F A)).IsHFinite A :=
  X.isHFinite_coh _ (fun j => EvalFacts.ofSFT_finite hF _ (h.projective j))

lemma bc (hF : DiffSpace.IsDR F) (h : Soft X)
    {t : A →+* B} (x : Fiber X t)
    (g : t.Flat ∨ ∀ i, Module.Flat A (Coh F X i)) (i : ℤ) :
    IsBC t (pull F x i) := by
  refine ((x.cart.rbc_pull (naiveBase F t)
    (fun j => EvalFacts.ofSFT_rbc hF _ _ (.inr ?_))).hbc g).isBC i
  have := h j
  exact ⟨inferInstanceAs (Flat (X.X j).π), vb_of_strict _ (LogSch.unitsMap_strict _) this⟩

open scoped nonZeroDivisors

/-- As in LogFam.Solid.spread, LogCharts.shrink_free, with
truncated theories. -/
lemma generic_bc {U : Cell (SchFT M)} (hF : DiffSpace.IsDR F)
    (h : SmoothProjCell U) :
    ∃ d : M, d ≠ 0 ∧ ∀ (t : M →+* ℂ) (_ : IsUnit (t d)) (x : Fiber U t) (i),
      IsBC t (pull F x i) := by
  classical
  have : IsNoetherianRing M := Algebra.FiniteType.isNoetherianRing ℚ _
  have l : Localizes M.inc M⁰ := by
    change Localizes (algebraMap M k) _
    unfold Localizes
    rw [toAlgebra_algebraMap]
    infer_instance
  have := (finite hF h).finite
  have fp (i) := Module.finitePresentation_of_finite M (Coh F U i)
  choose d ne spread using (fun i =>
    (bc hF h.smooth (.std U M.inc) (.inl M.flat) i).spread_free l)
  let S := (mem_cofinite.mp (finite hF h).cofinite).toFinset
  let D := ∏ i ∈ S, d i
  refine ⟨D,nonZeroDivisors.ne_zero (prod_mem fun i _ => ne i), ?_⟩
  let t := algebraMap M (Localization.Away D)
  have ht : t.Flat := RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat _ (Submonoid.powers D))
  let y := Fiber.std U t
  have b := bc hF h.smooth y (.inl ht)
  have fr (i) : Module.Free (Localization.Away D) (Coh F y.cell i) := by
    by_cases hi : i ∈ S
    · have unit : IsUnit (t (∏ i ∈ S, d i)) := IsLocalization.Away.algebraMap_isUnit D
      rw [map_prod, IsUnit.prod_iff] at unit
      exact spread i t (unit _ hi) _ (b i)
    · have : Subsingleton (Coh F U i) := by simpa [S] using hi
      exact Module.Free.of_basis ((b i).basis (Module.Free.chooseBasis M _))
  intro v uv
  obtain ⟨w,rfl⟩ : ∃ w, (w : Localization.Away D →+* ℂ).comp t = v :=
    ⟨IsLocalization.Away.lift D uv,RingHom.ext (IsLocalization.Away.lift_eq D uv)⟩
  intro x i
  rw [← y.comp'_lift x w rfl]
  let z := y.lift x w rfl
  have c := bc hF (Soft.std h.smooth t) z (.inr (fun _ => inferInstance)) i
  exact (c.comp (b i)).congr rfl (fun _ => (pull_comp y z _ _).symm)

end

/-! ## Range criterion -/

open MumfordTate Matrix Groups Module

variable {m : ℕ} {U : Cell (SchFT M)} {i : ℤ} {r : Frame U i (Fin m)}
variable {s : k →+* ℂ}

def coords (r : Frame U i (Fin m)) {t : M →+* ℂ} (x : Fiber U t) :
    x.cell.HD i →ₗ[ℂ] (Fin m → ℂ) :=
  (r.d (RingHom.id ℂ) x).equivFun.toLinearMap

def sc (r : Frame U i (Fin m)) (t : M →+* ℂ) :
    U.HN i →ₛₗ[t] (Fin m → ℂ) :=
  (coords r _).comp ((Fiber.std U t).evalN i)

variable [CrossKit]

lemma section_limit (hU : SmoothProjCell U) (h : r.Direct)
    (R : Tune s) (a : U.HN i) (j : Fin m) :
    R.lens.q (fun b => sc r (R.visit M b).c a j) = sc r (s.comp M.inc) a j := by
  let g := s.comp M.inc
  let y := Fiber.std U g
  obtain ⟨d,ne,bc⟩ := generic_bc .all hU
  have e : IsBC g (y.evalN i) :=
    ((IsBC.iff_bijective_id _).mpr
      (Soft.fromN hU.smooth (RingHom.id ℂ) y i)).comp
      (bc g (isUnit_iff_ne_zero.mpr
        (fun h => ne ((show Function.Injective g from s.injective.comp M.injective)
          (h.trans (map_zero g).symm)))) y i)
  let u b := (R.visit M b).c
  let f : U.HN i →ₛₗ[g] ℂ :=
    { toFun := fun x => R.lens.q (fun b => sc r (u b) x j)
      map_add' := by
        intro x x'
        simp only [map_add,Pi.add_apply]
        exact map_add R.lens.q _ _
      map_smul' := by
        intro c x
        simp only [map_smulₛₗ,Pi.smul_apply,smul_eq_mul]
        rw [show g c = R.lens.q (fun b => u b c) from (R.hom_eval c).symm]
        exact map_mul R.lens.q _ _ }
  obtain ⟨l,hl⟩ := e.exists_lift f
  obtain ⟨eta,h⟩ := h
  have eq : l = (LinearMap.proj j).comp (coords r y) := by
    apply (r.d (RingHom.id ℂ) y).ext
    intro p
    change l _ = (r.d (RingHom.id ℂ) y).equivFun _ j
    rw [Basis.equivFun_self, h]
    refine (hl (eta p)).trans ?_
    change R.lens.q (fun b => sc r (u b) (eta p) j) = _
    have z (b) : sc r (u b) (eta p) j = if p = j then 1 else 0 := by
      rw [← (r.d (RingHom.id ℂ) (.std _ (u b))).equivFun_self p j, h]
      rfl
    simp only [z]
    split
    · exact map_one R.lens.q
    · exact map_zero R.lens.q
  rw [eq] at hl
  exact (hl a).symm

lemma down_complex [ArchTheory] (T : Template M (Fin m)) (q) (v : Visit M) :
    T.dflag q v = T.dflag q (.complex v.c) := by
  have e (x) :
      (T.gsys v.s v.t).T (hodgeGauge v.s x) =
        (T.gsys (RingHom.id ℂ) v.c).T (hodgeGauge (RingHom.id ℂ) x) := by
    rw [← res_hodgeGauge (show (RingHom.id ℂ).comp v.s = v.s from rfl),
      (Core.sound T).res v.s v.t]
  unfold Template.dflag Template.bflag
  cases q <;> simp only [FlagIx.sub,RSys.W,RSys.F,RSys.hodgePiece,e] <;> rfl

theorem via [ArchTheory] (hU : SmoothProjCell U) (d : r.Direct) (s : k →+* ℂ) (q)
    (hF : DiffSpace.IsDR F) {Y : Cell (SchFT M)} (h : SmoothProjCell Y)
    (rel : Coh F Y i → U.HN i)
    (p : ∀ t : M →+* ℂ, ∃ (y : Fiber Y t) (c : Coh F y.cell i →ₗ[ℂ] (Fin m → ℂ)),
      (Template.cell r).dflag q (.complex t) = c.range ∧
      ∀ z, c (pull F y i z) = sc r t (rel z)) :
    Flows s ((Template.cell r).dflag q) := by
  have : IsNoetherianRing M := Algebra.FiniteType.isNoetherianRing ℚ _
  obtain ⟨n,L,l⟩ := (finite hF h).finite i |>.exists_fin
  let D (v : Visit M) : Matrix (Fin m) (Fin n) ℂ :=
    .of fun j b => sc r v.c (rel (L b)) j
  have f : Flows s D := by
    intro R
    have eq : mlim R.lens (fun b => D (R.visit M b)) = D (.generic M s) := by
      ext
      exact section_limit hU d R _ _
    rw [← eq]
    exact tracks_mlim ..
  obtain ⟨a,ha,bc⟩ := generic_bc hF h
  have : Nonempty (ModelQ k) := ⟨M⟩
  obtain ⟨N,e,u⟩ := M.exists_unit a ha
  apply (Flows.res_iff e).mp
  refine (congrArg (Flows s) (funext fun v => ?_)).mp ((f.map columns).restrict e)
  obtain ⟨y,c,r,w⟩ := p (v.res e).c
  rw [down_complex _ _ (v.res e), r, columns, range_mulVecLin,
    ← Submodule.map_top, ← (bc _ (u.map v.c) y i).span L l,
    Submodule.map_span, ← Set.range_comp]
  simp only [Function.comp_def, w]
  rfl

end ProperFlow
end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
