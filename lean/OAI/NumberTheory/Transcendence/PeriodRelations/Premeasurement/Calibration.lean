module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Parameters
import all OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Conditions
import OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient

/-!
# Calibrating a measurement

Port of `One/M/Mono` Calibration, Engine.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement

open MumfordTate.M hiding Farm

variable {k₀ : Type} [Field k₀] {ζ : k₀ →+* ℂ}

open CategoryTheory AlgebraicGeometry
open Cell Betti Module Matrix Groups

local notation "ιQ" => algebraMap ℚ ℂ

namespace Orchard

variable {F : Farm ζ}

namespace Ticket

variable {G : Orchard F} {B : G.Curve} (T : Ticket B)
  [Cube.BettiPair]

structure Calibration where
  d : G.Dial ℚ
  dc : G.Dial ℂ
  up : d.Up dc
  P : Shape
  b : Basis P.I ℚ (T.HB ℚ)
  based : T.cell.IntegralBasis (Sp.pt ζ) F.r b
  Q : (P.T → ℚ) →ₗ[ℚ] G.Env ℚ
  split : (T.reader d).Split b P.b Q

lemma calibrate [StiffGeometry] [HBFinite] [AnRegular] [Poincare]
    (hr : RichRestriction) (v : F.Vanish)
    (mark : T.Marked) (sharp : T.Sharp) :
    Nonempty T.Calibration := by
  obtain ⟨d,dc,h⟩ := T.station.dials G.host hr v
  obtain ⟨c,-,bright⟩ := mark
  have det := T.separate d sharp hr _
    (T.station.W_ne_zero G.host hr d _ (T.bright_inr c bright))
  have ex : (T.reader d).Exact := T.station.reader_exact G.host hr d
  have sep : (T.reader d).Separated := fun e he => det e (fun _ => he _)
  obtain ⟨u,f,t,b,based,x,y⟩ := T.cell.exists_integralBasis_flag _ _ ex.le
  have ad : (T.reader d).Adapted b := ⟨x,y⟩
  obtain ⟨A,Q,sp⟩ := ad.split ex sep
  exact ⟨⟨d,dc,h,⟨u,f,t,A⟩,b,based,Q,sp⟩⟩

namespace Calibration

variable {T} (C : T.Calibration)

def seat : Seat B.scene C.P ζ T.z where
  basis := C.b.map (T.inr ℚ).symm
  integral := by
    refine Seat.transportBasis C.based (T.inr ℤ).symm
      ((T.inr ℚ).symm.toLinearMap.restrictScalars ℤ) ?_ ?_ (C.b.map_apply _)
    · intro v
      change _ = (T.inr ℚ).symm _
      erw [LinearEquiv.eq_symm_apply, ← T.cast_inr, LinearEquiv.apply_symm_apply]
      congr 1
    · rw [(T.inr ℤ).symm.surjective.range_eq,Submodule.span_univ]

lemma seat_map (i) : T.inr ℚ (C.seat.basis i) = C.b i := by simp [seat]

lemma rep (x) : C.seat.basis.equivFun x = C.b.equivFun (T.inr ℚ x) := by
  simp [seat,Basis.equivFun_apply]

abbrev rise (v) := T.inr ℚ (B.scene.coeff ζ T.z ℤ ℚ v)

lemma coords (v) :
    C.b.equivFun (rise (T:=T) v) = (fun i => (C.seat.coords v i : ℚ)) := by
  rw [rise,← rep]
  exact funext fun i => (C.seat.integral.coords_apply v i).symm

section
variable [StiffGeometry]

lemma monQ (γ) :
    (C.seat.monQ γ).val = LinearMap.toMatrix C.b C.b (T.walk ℚ γ).toLinearMap := by
  ext i j
  rw [Seat.monQ_val,LinearMap.toMatrix_apply,LinearMap.toMatrix_apply]
  change C.seat.basis.equivFun (B.scene.tr ζ ℚ γ (C.seat.basis j)) i = _
  rw [rep,← T.walk_inr,seat_map]
  rfl

lemma valid [AnRegular] [Poincare] [Flashes] (hr : RichRestriction)
    (mark : T.Marked) (sharp : T.Sharp) :
    C.seat.Valid where
  good γ :=
    C.split.good_one ⟨_,_,T.relay C.d γ,(C.monQ γ).symm⟩
  emits {v} hv := by
    let η := rise (T:=T) v
    have ne : (T.reader C.d).W η ≠ 0 := by
      obtain ⟨c,hc,bright⟩ := mark
      obtain ⟨p,e⟩ := Flashes.orbit hv hc
      have eq : rise (T:=T) c = T.walk ℚ p η := by
        rw [rise,← e,B.scene.coeff_tr,← T.walk_inr]
      intro van
      apply T.station.W_ne_zero G.host hr C.d _ (T.bright_inr c bright)
      change (T.reader C.d).W (T.cell.castB _ _ _ _ _) = 0
      rw [T.cast_inr, ← rise, eq]
      exact ((T.relay C.d p).write η).trans (by rw [van,map_zero])
    constructor
    · intro hn
      apply ne
      rw [← C.split.letter_zero, Reader.letter_def, C.coords]
      ext i
      exact (congrArg (Int.cast : ℤ → ℚ) (congrFun hn i)).trans (Int.cast_zero)
    · have h γ :
          readVec ((C.seat.monQ γ).val *ᵥ (fun i => (C.seat.coords v i : ℚ))) =
            Reader.read C.b (T.walk ℚ γ η) := by
        rw [C.monQ,← C.coords,Basis.equivFun_apply,LinearMap.toMatrix_mulVec_repr]
        rfl
      simp only [h]
      exact C.split.span _ (T.separate C.d sharp hr η ne)
end

lemma one :
    pullMat ζ T.along.hom (C.seat.atBasis T.a T.here) C.b = 1 := by
  ext i j
  change ιQ (LinearMap.toMatrix _ _ _ i j) = _
  rw [LinearMap.toMatrix_apply,Seat.atBasis_apply,← T.inr_eq,C.seat_map,Basis.repr_self]
  by_cases h : i=j
  · subst j; simp
  · simp [h]

variable [AnRegular] [Poincare] [HBFinite]

abbrev bC := T.cell.castBasis (Sp.pt ζ) F.r ℚ ℂ C.b
abbrev shadow := C.seat.univ T.a T.here

lemma splitC :
    ∃ Qc, (T.reader C.dc).Split C.bC C.P.bC Qc ∧
      ∀ x, Qc (ιQ ∘ x) = G.castEnv ℚ ℂ (C.Q x) :=
  (T.station.reader_bc G.host C.up).split C.split _
    (fun _ => castBasis_apply ..) (fun _ _ => castBasis_repr ..)

variable [KunB]

lemma sym (g : Gauge ζ) :
    (T.reader C.dc).Sym C.bC (g.chi ^ F.r) ((C.seat.universal T.a T.here).T g)
      (G.host.envAct g) := by
  have e := g.pull_matrix T.along.hom (C.seat.atBasis T.a T.here) C.b
  rw [C.one,one_mul,mul_one] at e
  exact ⟨_,_,T.station.reader_symmetry G.host C.dc g,(g.matrix_actB C.b).trans e.symm⟩

lemma stable : C.seat.Stable T.a T.here := by
  obtain ⟨_,s,-⟩ := C.splitC
  exact fun g => s.good (C.sym g)

end Calibration
end Ticket

open Function

variable [HBFinite]

private lemma feed {m : Type} [Fintype m] [DecidableEq m]
    (V : GSys ζ m) {X : SchFT k₀} {i : ℤ} (r : ℕ)
    (p : (m → ℚ) →ₗ[ℚ] cohom ℚ (X.pt (Sp.pt ζ)) i)
    (q : (m → ℂ) →ₗ[ℂ] cohom ℂ (X.pt (Sp.pt ζ)) i)
    (bc : ∀ x, q (ιQ ∘ x) = extendH ℚ ℂ _ _ (p x))
    (act : ∀ (g : Gauge ζ) x,
      g.ordinary X i (q x) = g.chi ^ r • q ((V.T g).val *ᵥ x))
    {n : Type} [DecidableEq n] [Fintype n]
    (b : (single X).BBasis ζ i n) :
    let Y := ((single X).gsys ζ i b).tateTwist (GSys.tate ζ) r
    (Injective p → V.Subquotient Y) ∧ (Surjective p → Y.Subquotient V) := by
  intro Y

  let d := ordinaryBasis X ζ i b
  let A := LinearMap.toMatrix' (d.equivFun.toLinearMap ∘ₗ q)
  have f x : A *ᵥ x = d.equivFun (q x) := LinearMap.toMatrix'_mulVec ..
  have rat : IsRationalPoint ℚ A := by
    intro σ h
    ext k j
    obtain ⟨y,ey⟩ := (singleB (Sp.pt ζ) ℚ i X).surjective (p (Pi.single j 1))
    have e : A k j = ιQ (b.repr y k) := by
      have hz : ιQ ∘ Pi.single j (1:ℚ) = (Pi.single j 1 : m → ℂ) := by
        ext l
        by_cases l = j <;> simp [*]
      change (d.repr (q (Pi.single j 1))) k = _
      rw [← hz,bc, ← ey, ← singleB_castB]
      unfold d
      rw [ordinaryBasis,Basis.map_repr,LinearEquiv.trans_apply,
        LinearEquiv.symm_apply_apply,castBasis_repr]
    change σ (A k j) = A k j
    rw [e]
    exact h _

  have hom : V.IsHom Y A := by
    refine GSys.isHom_iff.mpr ⟨rat, fun g => ext_of_mulVec_single fun j => ?_⟩
    have t : (Y.T g).val =
        (g.chi ^ r)⁻¹ • LinearMap.toMatrix d d (g.ordinary X i) := by
      unfold Y d
      rw [g.toMatrix_ordinary,RSys.tateTwist_T,zpow_natCast,gl_smul_val,Units.val_pow_eq_pow_val,
        GSys.tate_gl1,inv_pow,gsys_T,g.val_gl]
    rw [← mulVec_mulVec, ← mulVec_mulVec, f,f,t,Matrix.smul_mulVec,
      Basis.equivFun_apply,Basis.equivFun_apply,LinearMap.toMatrix_mulVec_repr]
    rw [act, map_smul]
    exact (inv_smul_smul₀ (pow_ne_zero _ g.chi_ne_zero) _).symm
  replace f : A.mulVec = d.equivFun ∘ q := funext f
  have h := isBaseChange_extendH_pt ℚ ℂ X (Sp.pt ζ) i
  constructor
  · intro hi
    apply RSys.Subquotient.of_mono hom
    rw [f]
    exact d.equivFun.injective.comp
      (Reader.bc_injective ((IsBaseChange.linearMap ℚ ℂ).finitePow m) h p q bc hi)
  · intro hs
    apply RSys.Subquotient.of_epi hom
    rw [f]
    apply d.equivFun.surjective.comp
    intro x
    change x ∈ LinearMap.range q
    induction x using h.inductionOn with
    | tmul x =>
      obtain ⟨y,rfl⟩ := hs x
      exact ⟨_,bc y⟩
    | add _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul _ _ hx => exact Submodule.smul_mem _ _ hx

variable (G : Orchard F)

omit [HBFinite] in
lemma ontoAffine_cast (i : ℤ) (x) :
    G.ontoAffine ℂ i (extendH ℚ ℂ _ _ x) =
      extendH ℚ ℂ _ _ (G.ontoAffine ℚ i x) := by
  apply (G.locOut_bijective ℂ le_rfl i).1
  rw [pull_ontoAffine, ← extendH_pullH, ← extendH_pullH, pull_ontoAffine]

lemma ontoAffine_act (g : Gauge ζ) (i : ℤ) (x) :
    g.ordinary F.A i (G.ontoAffine ℂ i x) =
      G.ontoAffine ℂ i (g.ordinary G.S i x) := by
  apply (G.locOut_bijective ℂ le_rfl i).1
  rw [← g.ordinary_pull (G.pOpen F.U),pull_ontoAffine,pull_ontoAffine]
  exact g.ordinary_pull (G.inc F.U) _

variable {G} {B : G.Curve} {T : Ticket B}

lemma Ticket.Calibration.affine [AnRegular] [Poincare] [Cube.BettiPair] [KunB]
    (wl : WeakLefschetz.Affine)
    (C : T.Calibration) {n : Type} [DecidableEq n] [Fintype n]
    (b : (single F.A).BBasis ζ F.d n) :
    (((single F.A).gsys ζ F.d b).tateTwist (GSys.tate ζ) F.r).Subquotient C.shadow := by
  obtain ⟨Qc,s,bc⟩ := C.splitC
  refine (feed C.shadow F.r (G.ontoAffine ℚ F.d ∘ₗ C.Q) (G.ontoAffine ℂ F.d ∘ₗ Qc) ?_ ?_ b).2 ?_
  · intro x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,bc,castEnv,ontoAffine_cast]
  · intro g x
    have act : G.host.envAct g (Qc x) = g.chi ^ F.r • Qc ((C.shadow.T g).val *ᵥ x) := by
      rw [shadow,Seat.univ_T,(C.stable g).flag.shadow_eq]
      exact s.transform (C.sym g) _ x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,ontoAffine_act,← Host.envAct_host,
      act,map_smul]
  · intro x
    obtain ⟨e,rfl⟩ := T.station.surject wl x
    exact ⟨_,congrArg (G.ontoAffine ℚ F.d) (C.split.factor e).symm⟩

end Orchard

open Filter

theorem Existence.of_hypotheses [AnRegular] [Poincare] [Cube.BettiPair] [KunB]
    [HBFinite] [Flashes] (hr : RichRestriction) (wl : WeakLefschetz.Affine)
    (harvest : Harvest) (orchards : Orchards) (surv : SurvivalK) :
    Existence := by
  intro _ k _ _ ζ n _ _ Y h
  have t : Tendsto (fun d : ℕ => (d : ℤ)) atTop atTop :=
    tendsto_atTop.2 fun i => (eventually_ge_atTop i.toNat).mono fun d hd => by omega
  filter_upwards [t.eventually (harvest ζ Y h)] with d Hd
  obtain ⟨F,m,b,o,v,sub⟩ := Hd
  obtain ⟨G,curves⟩ := orchards F
  obtain ⟨B,big,good⟩ := Orchard.sharpTickets surv curves o
  refine ⟨F.n,F.r,Fin B.m,inferInstance,B.C,B.beacon,?_,big,?_⟩
  · refine ⟨B.witness.p ≫ B.witness.x,fun i => (PSpace.chart i : Set (PSpace (Fin (F.r+2))))ᶜ,
      fun i => (PSpace.chart i).isOpen.isClosed_compl,fun x => ?_,B.witness.faces⟩
    simpa using PSpace.exists_mem_chart x
  · filter_upwards [good] with a ha
    obtain ⟨T,e,mk,sharp⟩ := ha
    rw [← e]
    obtain ⟨C⟩ := T.calibrate hr v mk sharp
    exact ⟨C.P,T.z,T.here,C.seat,C.valid hr mk sharp,C.stable,sub.trans (C.affine wl b)⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement
