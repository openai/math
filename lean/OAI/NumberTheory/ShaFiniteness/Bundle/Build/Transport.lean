module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Square

/-!
# Changing coordinates and transporting along face isomorphisms
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}

namespace Kit
variable {K : Kit wt} {F G : K.Face}

namespace Chart


variable (A : K.Chart F)

section
variable {obj : K.C.Obj} {loc : ∀ v, Tower (K.motion v)} {base : ∀ v, (loc v).Lat}
variable (e : F.obj ≅ₒ obj) (j : ∀ v, F.loc v ≅ₜ loc v)
variable (h : ∀ v x, (j v).hom x ∈ base v ↔ x ∈ F.base v)

include h

@[implicit_reducible]
def shiftFrame (h : ∀ v x, (j v).hom x ∈ base v ↔ x ∈ F.base v) : K.Frame obj loc base where
  big := A.big
  label := A.label
  num := A.num
  p := e.hom.comp A.p
  q v := (j v).hom.comp (A.q v)
  surj := e.surjective.comp A.surj
  onto v := by
    refine ⟨fun _ hx => (h v _).mpr ((A.onto v).sends hx),fun x hx => ?_⟩
    have y := (h v ((j v).inv x)).mp (by rwa [(j v).right])
    obtain ⟨z,hz,eq⟩ := (A.onto v).lift _ y
    exact ⟨z,hz,by rw [Tower.Hom.comp_apply,eq,(j v).right]⟩

theorem shiftValid : (A.shiftFrame e j h).Valid := by
  have g : (A.shiftFrame e j h).pre ⊥ = A.pre ⊥ := by
    change A.pre (e.hom.comap ⊥) = _
    congr 1
    ext x
    exact map_eq_zero_iff e.hom e.bijective.1
  refine ⟨A.valid.upper,by rw [g]; exact A.valid.lower,fun v x => ?_⟩
  rw [g]
  exact (map_eq_zero_iff _ (Function.LeftInverse.injective (j v).left)).trans (A.valid.kernel v x)

theorem shift [K.Law] : ∃ z : Ink K.Chart obj loc base,
    A.Arrow z.label e.hom (fun v => (j v).hom) ∧
    z.label.Arrow A e.symm.hom (fun v => (j v).symm.hom) :=
  ⟨(A.shiftValid e j h).ink,
   ⟨_,_,Law.id A.label,fun x => ⟨x,rfl,rfl⟩,fun _ x => ⟨x,rfl,rfl⟩⟩,
   ⟨_,_,Law.id A.label,fun x => ⟨x,rfl,e.symm_apply_apply _⟩,
      fun v x => ⟨x,rfl,(j v).left _⟩⟩⟩

end

theorem transport [K.Law] (e : F.Iso G) :
    ∃ B : K.Chart G,
      A.Arrow B e.cold.hom (fun v => (e.hot v).hom) ∧
      B.Arrow A e.cold.symm.hom (fun v => (e.hot v).symm.hom) := by
  refine ⟨⟨_, A.shiftValid e.cold e.hot e.base, ?_⟩,
    ⟨_,_,Law.id A.label,fun x => ⟨x,rfl,rfl⟩,fun _ x => ⟨x,rfl,rfl⟩⟩,
    ⟨_,_,Law.id A.label,fun x => ⟨x,rfl,e.cold.symm_apply_apply _⟩,
      fun v x => ⟨x,rfl,(e.hot v).left _⟩⟩⟩
  intro v X x
  have r := e.red v (e.cold.hom.comap X) (A.q v x)
  rw [Obj.Hom.map_comap_of_surjective e.cold.bijective.2] at r
  exact r.trans (A.match_red ..)

end Chart
end Kit
end WC
end OAI.NumberTheory.ShaFiniteness
