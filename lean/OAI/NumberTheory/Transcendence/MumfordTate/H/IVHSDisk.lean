module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSConn
public import OAI.NumberTheory.Transcendence.Geo.Katz.DiskSpec
public import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps
public import OAI.NumberTheory.Transcendence.Geo.Log.EvalSpec
import OAI.NumberTheory.Transcendence.Geo.Log.VB
import OAI.NumberTheory.Transcendence.Geo.Cx.RBCPrincipal
import OAI.NumberTheory.Transcendence.Geo.Cx.RBCExact
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-!
# Period expansion on a disk

Use Katz disk comparison on the one-term diagram. Transfer via
map/single identifications; pointwise periods everywhere recover
the analytic horizontal sections.

Lastly base change supplies the remaining line-dependent
inputs. Thus `variation` conditioned only on cohomological
inputs and pointwise filtration alignment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.IVHS

open AlgebraicGeometry CategoryTheory

open LogFam

attribute [local irreducible]
  DiffSpace.derived
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
  Cx.Hom.H Cell.betSh
  LogFam.katz Conn.conn

def period : Period :=
  fun Y n =>
    (Cell.single Y).period (.id ℂ) n ∘ₗ
      (Cell.single Y).fromN n ∘ₗ
        (Full.single Y n).symm.toLinearMap

lemma period_apply (Y n x) :
    period Y n x = (Cell.single Y).period (.id ℂ) n
      ((Cell.single Y).fromN n ((Full.single Y n).symm x)) := rfl

lemma period_bijective [Geo.Comparison] {Y : SchFT ℂ} (sm : Smooth Y.π) (n : ℤ) :
    Function.Bijective (period Y n) :=
  ((IsBC.iff_bijective_id _).mp ((Cell.single Y).isBC_period (.id ℂ) n)).comp
    (((Cell.single Y).fromN_bijective (.id ℂ) (fun _ => sm) n).comp
      (Full.single Y n).symm.bijective)

namespace Conn


section
open Cell
variable {J D : Type*} [Category* J] [Category* D]

lemma through_map (F : J ⥤ D) (Q : Dᵒᵖ ⥤ Cx) (i : J) :
    (cohSingleIso Q (F.obj i)).hom.comp
        ((pull Q (mapSingleIso F i).inv).comp ((single i).cohMapIso F Q).inv) =
      (cohSingleIso (F.op ⋙ Q) i).hom := by
  simpa only [cohAlong, cohNat_id, Cx.Hom.comp_id, Cx.NatX.id_app, Cx.Hom.id_comp]
    using cohSingleIso_along (F.op ⋙ Q) F (.id _) i

attribute [local irreducible] Cell.coh Cell.cohNat

lemma through_mapH (F : J ⥤ D) (Q : Dᵒᵖ ⥤ Cx) (i : J) (n : ℤ) (x) :
    (cohSingleIso Q (F.obj i)).hom.H n ((Cell.pull Q (mapSingleIso F i).inv).H n
      (((single i).cohMapIso F Q).inv.H n x)) =
    (cohSingleIso (F.op ⋙ Q) i).hom.H n x := by
  simp only [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H]
  rw [through_map F Q i]

end

attribute [local irreducible] Cell.coh Cell.cohNat

variable {K L : Type} [CommRing K] [CommRing L]

lemma ft (X : SchFT K) (j : Shape) : IsSFT ((diagram X).obj j).π.hom := inferInstanceAs (IsSFT X.π)

lemma toSFT_eq (X : SchFT K) : toSFT (diagram X) (ft X) = diag X := rfl

def e (X : SchFT K) : W.map (diag X) ≅ Cell.single X := Cell.mapSingleIso (diag X) pt

def cart {X : SchFT K} {Y : SchFT L} {u : Sp L ⟶ Sp K} (c : SFT.Cart u Y X) :
    SFT.CartNat u (diag Y) (diag X) where
  app _ := c
  comm _ := (Category.id_comp c.hom).trans (Category.comp_id c.hom).symm

lemma eval_map {X : SchFT K} {Y : SchFT L} {σ : K →+* L}
    (c : SFT.Cart (Sp.map σ) Y X) (n : ℤ) (x) :
    eval Y n ((cart c).units.hcell W n x) = Full.sp c n (eval X n x) :=
  vertex_nat (cart c).units.dr pt n x

lemma specialize_aux {Y : SchFT ℂ} [Geo.Comparison] (n x y)
    (h : (W.map (diag Y)).PeriodNRel (.id _) n
      ((W.mapN (diag Y) n).symm x) (Cell.pullB (Sp.pt (.id ℂ)) ℂ n (e Y).hom y)) :
    period Y n (eval Y n x) = y := by
  have hp := (Cell.period_eq_iff _ _ _ _ _).mpr h.periodRel
  have hn : (Full.single Y n).symm (eval Y n x) =
        (Cell.pull (Geo.N ℂ) (e Y).inv).H n ((W.mapN (diag Y) n).symm x) := by
    rw [LinearEquiv.symm_apply_eq]
    exact (through_mapH (diag Y) (Geo.N ℂ) pt n x).symm
  rw [period_apply, hn, ← Cell.pullD_fromN, Cell.period_pullD, hp]
  exact (Cell.pullBIso (Sp.pt (.id ℂ)) ℂ n (e Y)).symm_apply_apply y

lemma pullB_eval {P : Param} {X : SchFT P.R} {U : Set ℂ} {n : ℤ}
    (h : ∀ z ∈ U, P.Good z)
    (x : (Cell.single X).probeB (P.probe U h) ℂ n)
    (z : U) {Y : SchFT ℂ} (c : FiberMap (h z z.2) Y X)
    {s : (Sp P.R).pt ℂ} (hz : P.probe U h z = s)
    (hu : (Sp.map (P.ev z (h z z.2))).pt (Sp.pt (.id ℂ)) = s) :
    Cell.pullB (Sp.pt (.id ℂ)) ℂ n (e Y).hom (evalFiber h z.2 c x) =
      (W.cartAlong (cart c)).pullB ℂ n hu
        ((W.map (diag X)).evB ℂ n (P.probe U h) z hz
          (Cell.pullS (SFT.anProbe (P.probe U h)) ℂ n (e X).hom x)) := by
  obtain rfl : Sp.pt (P.ev z (h z z.2)) = s :=
    (P.probe_apply U h z).symm.trans hz
  rw [evalFiber_apply, ← Cell.pullS_evB]
  exact (Cell.Along.comm_cartAlong_single (cart c) pt).pullB ℂ n hu _

section Ball

open TopologicalSpace LogSch

attribute [local irreducible] M M.sp DR LogFam.DMap.hcell Cell.mapN eval

variable {P : Param} {X : SchFT P.R} {n : ℤ}
  {U : Opens ℂ} (h : ∀ z ∈ U, P.Good z)
  (x : (Cell.single X).probeB (P.probe U h) ℂ n)
  {ι : Type} [Fintype ι] (b : Module.Basis ι P.R (Full X n))

def basis : HBasis (diagram X) (spScalars P.R) W n ι :=
  b.map (eval X n).symm

omit [Fintype ι] in
lemma eval_basis (i) : eval X n (basis b i) = b i := by
  simp [basis]

def sol (g : ι → HolFunc U) : Prop :=
  Solution (diagram X) (ft X) P.proj P.dt P.t 1 (P.diskMap U h)
    (P.probe U h) (basis b)
    (Cell.pullS (SFT.anProbe (P.probe U h)) ℂ n (e X).hom x) g

lemma solve [DiskTheorem] (sm : Smooth X.π) (pr : IsProjective X.π)
    (ball : ∃ z r, 0 < r ∧ (U : Set ℂ) = Metric.ball z r) :
    ∃ g, sol h x b g := by
  unfold sol
  let : IsIso (𝟙 (Sp P.R)) := IsIso.id _
  refine DiskTheorem.solve (tr sm) (fun _ => pr)
    (fun _ => admissible_ofSFT _ X)
    (fun _ => inferInstanceAs (Smooth (X.π ≫ P.abs))) (s := 𝟙 (Sp P.R))
    (Category.id_comp _) P.hasDeriv_t ball (P.isDiskMap U h) ?_ (basis b) (ft X) _
  intro z
  rw [P.diskPt, P.probe_apply]
  exact Scheme.pt.pt_id _

variable {h x b} {g : ι → HolFunc U} (st : sol h x b g)
include st

lemma horizontal (z : U) (i : ι) :
    deriv (g i).fn z +
      ∑ j, P.ev z (h z z.2) (b.repr (conn P X n (b j)) i) * (g j).fn z = 0 := by
  have eq := Solution.horizontal st i
  have c (j) : (basis b).repr (katz (diagram X) P.proj P.dt W n (basis b j)) =
        b.repr (conn P X n (b j)) := by
    simp [basis, Module.Basis.map_repr, eval_katz]
  simp only [c, map_one, one_mul] at eq
  have hz := congrArg (HolFunc.eval z) eq
  simp only [map_add, map_zero, map_sum, map_mul, HolFunc.eval_apply, P.diskMap_apply] at hz
  simp only [HolFunc.fn_coe, ← HolFunc.derivative_apply]
  exact hz

lemma spec [Geo.Comparison] (z : U) {Y : SchFT ℂ}
    (c : FiberMap (h z z.2) Y X) :
    period Y n (∑ i, (g i).fn z • Full.sp c n (b i)) = evalFiber h z.2 c x := by
  have hy : (∑ i, (g i).fn z • Full.sp c n (b i)) =
      eval Y n (∑ i, g i z • (cart c).units.hcell W n (basis b i)) := by
    simp only [map_sum, map_smul, eval_map, eval_basis, HolFunc.fn_coe]
  have hz : (Sp.map (P.ev z (h z z.2))).pt (Sp.pt (.id ℂ)) = P.probe U h z := by
    rw [P.probe_apply]; simp
  rw [hy]
  apply specialize_aux
  rw [pullB_eval h x z c rfl hz, map_sum]
  simp only [map_smul]
  exact Solution.specialize st z (cart c).units (cart c) (fun _ => rfl) hz

end Ball

attribute [local irreducible] M M.sp DR LogFam.DMap.hcell Cell.mapN eval period

theorem disk [DiskTheorem] [Geo.Comparison] {P : Param} {X : SchFT P.R}
    (sm : Smooth X.π) (pr : IsProjective X.π) :
    Disk period (conn P X) where
  solve n {U} nb h x {ι} _ b := by
    obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp nb
    let V : TopologicalSpace.Opens ℂ := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
    let z₀ : V := ⟨0, Metric.mem_ball_self hr⟩
    let j : C(V, U) := ⟨Set.inclusion sub, continuous_inclusion _⟩
    have h' : ∀ z ∈ V, P.Good z := fun z hz => h z (sub hz)
    have hj : ∀ z, P.probe U h (j z) = P.probe V h' z := fun _ => rfl
    let x' := (Cell.single X).resB ℂ n _ _ j hj x
    obtain ⟨g, st⟩ := solve h' x' b sm pr ⟨_, _, hr, rfl⟩
    refine ⟨fun i => (g i).fn, fun i => (g i).analyticAt z₀, horizontal st z₀, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
    intro _ Y c
    refine (spec st ⟨z, hz⟩ c).trans ?_
    unfold x'
    rw [evalFiber_apply, evalFiber_apply, Cell.evB_resB]
    rfl

end Conn

/-! ## Base change and synthesis -/

open DiffSpace
attribute [local irreducible] DiffSpace.derivedF DiffSpace.incF
variable {P : Param} {X : SchFT P.R}
variable [EvalFacts] {T : Theory}

attribute [local irreducible] Scheme.Hom.spSections

lemma base_change (t : IsDR T) (sm : Smooth X.π) (pr : IsProjective X.π) :
    BaseChange T P X := by
  have fl : (lg X).FlatFamily :=
    ⟨inferInstanceAs (Flat X.π), (lg X).vb_of_strict (LogSch.unitsMap_strict _) sm⟩
  let := T.scalar ((lg X).spaceScalar (LogSch.spScalars P.R))
  have rbc {z} {gz : P.Good z} {Y : SchFT ℂ} (c : FiberMap gz Y X) :
      letI := T.scalar ((lg Y).spaceScalar (LogSch.spScalars ℂ))
      (T.map (lgMap c).space).RBC (P.ev z gz) := by
    let : IsIso (𝟙 (Sp P.R)) := IsIso.id _
    let : IsIso (𝟙 (Sp ℂ)) := IsIso.id _
    have h := EvalFacts.vertex_rbc (S := LogSch.units (Sp ℂ)) (T := P.base) (f := lgMap c)
      t (P.ev z gz) (𝟙 (Sp P.R)) (𝟙 (Sp ℂ))
      fl.admissible (inferInstanceAs (IsSFT X.π)) (lgMap_bc c)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (Or.inr fl)
    exact h
  constructor
  · exact (EvalFacts.ofSFT_finite t X pr).finite
  · intro free z gz Y c n
    let := T.scalar ((lg Y).spaceScalar (LogSch.spScalars ℂ))
    exact (rbc c).isBC n (Or.inr (fun j _ =>
      letI := free j
      inferInstanceAs (Module.Flat P.R (M T X j))))
  · intro z gz Y c n x
    have principal : Cx.Principal (P.ev z gz) (P.delta z) :=
      ⟨fun a => ⟨_, P.ev_const z gz a⟩, P.ker_ev z gz,
       isRegular_iff_ne_zero.mpr (P.delta_ne_zero z)⟩
    let := T.scalar ((lg Y).spaceScalar (LogSch.spScalars ℂ))
    exact ((rbc c).H_eq_zero_iff principal x).mp

def Aligns (ϕ : SingleFil) : Prop :=
  ∀ Y : SchFT ℂ, Smooth Y.π → IsProjective Y.π →
    Strict Y ∧ ∀ p n x, period Y n x ∈ ϕ Y n p ↔ x ∈ imageF p Y n

theorem variation.{u} [DiskTheorem] [Geo.Comparison] {ϕ : SingleFil} (a : Aligns ϕ) :
    LineVariation.{u} ϕ := by
  refine reduction ϕ period (fun P X sm pr =>
    ⟨Conn.conn P X, ?_, base_change .all sm pr, fun p => base_change (.cut p) sm pr,
      Conn.differential sm, Conn.disk sm pr⟩)
  intro z gz Y c
  have smY : Smooth Y.π := MorphismProperty.of_isPullback c.pb sm
  obtain ⟨s, e⟩ := a Y smY (pr.of_isPullback c.pb)
  exact ⟨s, period_bijective smY, e⟩

end OAI.NumberTheory.Transcendence.MumfordTate.H.IVHS
