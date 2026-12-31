module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Atlas
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canvas
import OAI.NumberTheory.Langlands.Plaque.GeoPi
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-! Reading plaque functions at framed representatives. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Wall MGL Plaques MulOpposite
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p)

def AtFrame (x d : AutoSpace S.n F) : Prop :=
  letI := l.action
  ∃ j ∈ l.unitK, l.geometry.Blur (op j • x) d

variable [HaveLocale]

lemma framed (v : S.FanMap) {d} :
    d ∈ v.land ↔ ∃ x ∈ v.front, AtFrame l x d := by
  let := l.action
  rw [← v.cart_land l, Plaque.Geo.Cartogram.mem_land]
  exact ⟨fun ⟨j, hj, x, hx, h⟩ ↦ ⟨x, hx, j, hj, h⟩, fun ⟨x, hx, j, hj, h⟩ ↦ ⟨j, hj, x, hx, h⟩⟩

variable (C : Wall.Canvas (l.setting Unit))


lemma at_blur (u : C.space) {x d}
    (h : l.geometry.Blur x d) :
    u.val (fun _ => d) = u.val (fun _ => x) := by
  let := l.action
  let := (l.setting Unit).action
  obtain ⟨k,rfl⟩ := h
  let X : (l.setting Unit).D := fun _ => x
  let Y : (l.setting Unit).D := fun _ => l.geometry.blur x k
  let T : Submodule ℂ (BFun (l.setting Unit).D) :=
    (evalCLM Y).toLinearMap.eqLocus (evalCLM X).toLinearMap
  change u.val ∈ T
  refine Submodule.topologicalClosure_minimal _ (show _ ≤ T from Submodule.span_le.mpr ?_)
    (isClosed_eq (evalCLM Y).continuous (evalCLM X).continuous)
    (C.max u.property)
  rintro _ ⟨s, hs, rfl⟩
  have h : Y ∈ s ↔ X ∈ s :=
    Set.ext_iff.mp (((l.geometry_OK.pi Unit).matches.small s).mp hs |>.invariant (fun _ => k)) X
  change ind s Y = ind s X
  rw [ind_apply, ind_apply]
  by_cases k : X ∈ s
  · rw [Set.indicator_of_mem (h.mpr k), Set.indicator_of_mem k]
  · rw [Set.indicator_of_notMem (h.not.mpr k), Set.indicator_of_notMem k]


lemma at_frame (u : C.space)
    (hu : ∀ j ∈ l.unitK, C.rep j u = u)
    {x d} (h : AtFrame l x d) :
    u.val (fun _ => d) = u.val (fun _ => x) := by
  obtain ⟨j, hj, eq⟩ := h
  exact (at_blur l C u eq).trans
    (congrArg (fun v => v.val (fun _ => x)) (hu j hj))

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

