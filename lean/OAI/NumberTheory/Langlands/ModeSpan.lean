module

public import OAI.NumberTheory.Langlands.Multiplicity
public import OAI.NumberTheory.Langlands.ModeIrred
public import OAI.NumberTheory.Langlands.UOpsBasic
public import OAI.NumberTheory.Langlands.FRep.Unitary
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.UOpsInduction

/-!
# Mode induction and time eigenspan
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands


namespace FRep

open Analysis.Langlands

variable {K : Type*} [Group K] [TopologicalSpace K]

theorem UNITARY.mode_induction
    {P : (X : FRep ℂ (TimeGroup K)) → X.UNITARY → Prop}
    {X : FRep ℂ (TimeGroup K)} (h : X.UNITARY)
    (zero : P 0 (by simp))
    (mode : ∀ p : TimeMode K, P p.rep p.urep.rep_UNITARY)
    (prod : ∀ X Y hX hY, P X hX → P Y hY → P (X.prod Y) (hX.prod hY))
    (iso : ∀ X Y hX hY, X.Iso Y → P X hX → P Y hY) : P X h := by
  refine h.semisimple.induction (P := fun X ↦ ∀ hX, P X hX)
    (fun X Y he hi hY ↦ iso X Y (he.unitary.mpr hY) hY he (hi _)) (fun _ ↦ zero) ?_ h
  intro X Y hs _ ih hp
  obtain ⟨hX, hY⟩ := unitary_prod.mp hp
  refine prod X Y hX hY ?_ (ih hY)
  let t : UDual (TimeGroup K) := ⟨X.ucl hX, (X.simple_ucl hX).mpr hs⟩
  obtain ⟨p,hp⟩ := TimeMode.irred_surjective t
  exact iso _ X _ hX
    (p.irred_iso.symm.trans (by rw [hp]; exact X.ucl_iso hX)) (mode p)

theorem UNITARY.time_induction {X : FRep ℂ (TimeGroup K)} (h : X.UNITARY) :
    ∀ (P : X → Prop),
      (∀ t x, (∀ r, X.ρ (r, 1) x = timeChar t r • x) → P x) →
      (∀ x y, P x → P y → P (x+y)) → ∀ x, P x := by
  induction h using UNITARY.mode_induction with
  | zero => exact fun P hp _ x ↦ hp 0 x (fun r ↦ Subsingleton.elim ..)
  | mode p =>
    exact fun P hp _ x ↦ hp (-p.2) x (fun r ↦ by
      change p.act _ x = _
      rw [TimeMode.act_apply]; simp; rfl)
  | prod X Y _ _ hX hY =>
    intro P hp ha
    change X × Y → Prop at P
    change ∀ x y : X × Y, P x → P y → P (x+y) at ha
    change ∀ x : X × Y, P x
    rintro ⟨x,y⟩
    have xl : P (x,0) := hX (fun x ↦ P (x,0))
      (fun t x hx ↦ hp t (x,0) (fun r ↦ Prod.ext (hx r) (by
        change Y.ρ _ 0 = _ • (0 : Y)
        rw [map_zero, smul_zero])))
      (fun x x' h h' ↦ by simpa using ha (x,0) (x',0) h h') x
    have yr : P (0,y) := hY (fun y ↦ P (0,y))
      (fun t y hy ↦ hp t (0,y) (fun r ↦ Prod.ext (by
        change X.ρ _ 0 = _ • (0 : X)
        rw [map_zero, smul_zero]) (hy r)))
      (fun y y' h h' ↦ by simpa using ha (0,y) (0,y') h h') y
    simpa using ha (x,0) (0,y) xl yr
  | iso X Y _ _ h hx =>
    obtain ⟨e⟩ := h
    intro P hp ha y
    obtain ⟨x,rfl⟩ := e.toLinearEquiv.surjective y
    exact hx (fun x ↦ P (e x))
      (fun t x h ↦ hp t (e x) (fun r ↦ by
        have eq : e (X.ρ (r,1) x) = Y.ρ (r,1) (e x) := e.isIntertwining ..
        rw [← eq, h, map_smul]))
      (fun _ _ h h' ↦ by rw [map_add]; exact ha _ _ h h') x

end FRep

theorem HilbRep.Unitary.flowRep {G : Type*} [Group G] [TopologicalSpace G]
    {E : HilbRep G} [FiniteDimensional ℂ E] (h : E.Unitary) :
    E.flowRep.UNITARY := by
  rw [FRep.UNITARY_iff]
  constructor
  · intro x f
    change E →ₗ[ℂ] ℂ at f
    exact f.continuous_of_finiteDimensional.comp (E.continuous_ρ x)
  · intro x f
    change E →ₗ[ℂ] ℂ at f
    change E at x
    refine ⟨‖f.toContinuousLinearMap‖ * ‖x‖, fun g ↦ ?_⟩
    rw [← h g x]
    exact f.toContinuousLinearMap.le_opNorm (E.ρ g x)

end OAI.NumberTheory.Langlands
