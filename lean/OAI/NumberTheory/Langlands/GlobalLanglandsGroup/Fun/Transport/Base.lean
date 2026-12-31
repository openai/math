module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transport.Corr
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Galois
public import OAI.NumberTheory.Langlands.FlathBasic
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCAPI
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transport.Smooth
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transport.Slots

/-! Base change across isomorphism is usual transport. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transport

open _root_.NumberField

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]


open Isobar

variable (e : F ≃+* E) {n : ℕ} [NeZero n]

@[expose] def carry (π : TotalCusp F) : TotalCusp E :=
  .of (move e π.cusp)

@[expose] def Usual : Prop :=
  ∀ I : Isobar F, act e I = I.map (carry e)

variable [HasFlath] [HasNonarchAdmissibility] [LocalReciprocityGL]

private theorem fin (b : LocalMaps e) (π : UCusp F n) (w : FinPlace E) :
    (move e π).params.finite w = (π.params.bc b).finite w := by
  let v := w.restrict (e : F →+* E)
  have h : w.toPlace.restrict e = v.toPlace := rfl
  let w' : LocalMaps.FinFiber (e : F →+* E) v := ⟨w,rfl⟩
  let a : ContinuousRingEquiv v.Comp w.Comp := atLoc e h
  have he : ∀ x, a x = (b.finite v w').base x :=
    v.toPlace.comp_ext a.continuous (b.cont_fin v w') (fun x ↦
      (Place.map_algebraMap _ h x).trans (b.comm_fin v w' x).symm)
  change localRec ((move e π).loc w.toPlace).toIrr =
    (localRec (π.loc v.toPlace).toIrr).comp (b.mapFin v w')
  rw [loc_move _ h π, slide a]
  exact LocalReciprocityGL.transport a _ (b.cont_fin v w') he _

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasCoeff K]

theorem usual (h : TransferCoeff K) (t : Transfer) : Usual e := by
  intro I
  unfold act
  induction I using Multiset.induction_on with
  | empty => exact h.bc_zero _
  | @cons p I ih =>
    rw [← Multiset.singleton_add,h.bc_add,Multiset.map_add,Multiset.map_singleton,ih]
    congr 1
    symm
    change of (move e p.cusp) = bc _ (of p.cusp)
    apply ((t.base _).bc _ default).unique
    intro w
    rw [params_of,params_of]
    exact fin e _ _ w

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transport
