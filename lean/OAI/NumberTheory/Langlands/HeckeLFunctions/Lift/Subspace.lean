module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Resm
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Locally
public import Mathlib.Basic.Real.Basic

/-!
# Subspaces of vector-valued presheaves

Utilities for coefficient sheaves in Paper 3.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift
open FundamentalCurve.Sites CategoryTheory

variable {k : Type} [CommRing k] {X : Display k}

/-- Real vector space valued presheaves. -/
abbrev VP (X : Display k) := X.Testᵒᵖ ⥤ ModuleCat.{1} ℝ

/-- Subpresheaf of a vector space valued presheaf. -/
@[ext]
structure VSub (F : VP X) where
  on : ∀ Y, Submodule ℝ (VAt F Y)
  res ⦃Y Z⦄ (f : Z ⟶ Y) {x} : x ∈ on Y → resm F f x ∈ on Z

namespace VSub

variable {F G : VP X} (S : VSub F)

/-- Locally tested. -/
def IsLocal : Prop :=
  ∀ (Y : X.Test) (x : VAt F Y), (Locally Y fun Z f => resm F f x ∈ S.on Z) → x ∈ S.on Y

/-- The subpresheaf. -/
abbrev pre : VP X where
  obj Y := ModuleCat.of ℝ (S.on Y.unop)
  map f := ModuleCat.ofHom ((resm F f.unop).restrict (fun _ => S.res f.unop))
  map_id Y := ModuleCat.hom_ext <| LinearMap.ext fun x => Subtype.ext <| by
    change resm F (𝟙 Y).unop x.val = x.val
    rw [unop_id, resm_id, LinearMap.id_apply]
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun x => Subtype.ext <|
    resm_comp_apply F g.unop f.unop x.val

/-- Inclusion into ambient presheaf. -/
def incl : S.pre ⟶ F := mkAppm (fun Y => (S.on Y).subtype) fun _ _ _ _ => rfl

@[simp] theorem val_res {Y Z} (f : Z ⟶ Y) (x : VAt S.pre Y) :
    (resm S.pre f x).val = resm F f x.val := rfl

instance : PartialOrder (VSub F) :=
  PartialOrder.lift on (fun _ _ h => VSub.ext h)

/-- Local saturation of a subpresheaf. -/
def close : VSub F where
  on Y :=
    { carrier := {x | Locally Y fun Z f => resm F f x ∈ S.on Z}
      zero_mem' := Locally.all fun Z f => by rw [map_zero]; exact (S.on Z).zero_mem
      add_mem' := fun hx hy => (Locally.and hx hy).mono fun Z f h => by
        rw [map_add]
        exact (S.on Z).add_mem h.1 h.2
      smul_mem' := fun c _ hx => Locally.mono hx fun Z f h => by
        rw [map_smul]
        exact (S.on Z).smul_mem _ h }
  res _ _ f _ hx := (Locally.pull hx f).mono fun _ _ h => by
    rwa [← resm_comp_apply]

theorem mem_close {Y} {x} :
    x ∈ S.close.on Y ↔ Locally Y fun Z f => resm F f x ∈ S.on Z := Iff.rfl

theorem le_close : S ≤ S.close :=
  fun _ _ hx => Locally.all fun _ f => S.res f hx

theorem close_local : S.close.IsLocal :=
  fun _ _ h => h.bind fun _ _ hh => Locally.mono hh fun _ _ h' => by
    rwa [resm_comp_apply]

/-- Preimage of subpresheaf. -/
def comap (g : G ⟶ F) : VSub G where
  on Y := (S.on Y).comap (appm g Y)
  res _ _ f _ hx := by
    rw [Submodule.mem_comap, ← resm_appm]
    exact S.res f hx

theorem IsLocal.comap {S : VSub F} (h : S.IsLocal) (g : G ⟶ F) :
    (S.comap g).IsLocal :=
  fun _ _ hh => h _ _ (hh.mono fun _ _ h' => by rw [resm_appm]; exact h')

/-- Image of subpresheaf. -/
def map (g : F ⟶ G) : VSub G where
  on Y := (S.on Y).map (appm g Y)
  res _ _ f _ := by
    rintro ⟨x, hx, rfl⟩
    rw [resm_appm]
    exact ⟨_, S.res f hx, rfl⟩

end VSub
end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift
