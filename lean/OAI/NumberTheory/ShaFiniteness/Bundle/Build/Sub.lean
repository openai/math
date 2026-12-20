module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Square
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Interval

/-!
# Tightening the numerator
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


variable (A : K.Chart F) (U : F.obj.Cut)

def numIncl : (A.pre U).sub ⟶ₒ A.num.sub :=
  (A.pre U).incl.restrict A.num (by simpa using A.pre_le U)

def hotIncl (v) : (A.big.red v (A.pre U)).sub ⟶ₜ (A.big.red v A.num).sub :=
  (A.big.red v (A.pre U)).incl.restrict _ fun x => A.big.red_mono v (A.pre_le U) x.2

@[implicit_reducible]
def subFrame : K.Frame (F.sub U).obj (F.sub U).loc (F.sub U).base where
  big := A.big
  label := A.label
  num := A.pre U
  p := (A.p.comp (A.numIncl U)).restrict U (by
    intro y hy
    obtain ⟨x,rfl⟩ := Obj.Hom.mem_range.mp hy
    exact (A.mem_pre U (A.numIncl U x)).mp x.2)
  q v := ((A.q v).comp (A.hotIncl U v)).restrict (F.red v U)
    (fun x => (A.match_red v U (A.hotIncl U v x)).mpr x.2)
  surj := by
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := A.surj y
    exact ⟨⟨x.1,(A.mem_pre U x).mpr hy⟩,rfl⟩
  onto v := by
    constructor
    · intro x hx
      exact (A.onto v).sends (show A.hotIncl U v x ∈ (A.big.red v A.num).subLat _ from hx)
    rintro ⟨y,hy⟩ h
    obtain ⟨x,hx,rfl⟩ := (A.onto v).lift _ (show y ∈ F.base v from h)
    exact ⟨⟨x.1,(A.match_red v U x).mp hy⟩,hx,rfl⟩

theorem subFrame_pre (X) : (A.subFrame U).pre X = A.pre (U.incl.map X) := by
  apply le_antisymm
  · refine Obj.Hom.map_le.mpr fun x hx => (A.mem_pre _ (A.numIncl U x)).mpr ?_
    exact Obj.Hom.mem_map.mpr ⟨_,Obj.Hom.mem_comap.mp hx,rfl⟩
  refine Obj.Hom.map_le.mpr fun x hx => ?_
  obtain ⟨y,hy,e⟩ := Obj.Hom.mem_map.mp (Obj.Hom.mem_comap.mp hx)
  have h : x.1 ∈ A.pre U := (A.mem_pre U x).mpr (by rw [← e]; exact y.2)
  apply ((A.subFrame U).mem_pre X ⟨x.1,h⟩).mpr
  rwa [show (A.subFrame U).p ⟨x.1,h⟩ = y from Subtype.ext e.symm]

theorem subFrame_bot : (A.subFrame U).pre ⊥ = A.pre ⊥ := by
  rw [A.subFrame_pre,Obj.Hom.map_bot]

variable (h : A.d U ≠ ⊥)

@[implicit_reducible]
def sub (h : A.d U ≠ ⊥) : K.Chart (F.sub U) where
  frame := A.subFrame U
  valid := {
    upper := (A.good_iff U).mp h
    lower := by rw [A.subFrame_bot]; exact A.valid.lower
    kernel v x := by
      rw [A.subFrame_bot]
      exact (Subtype.ext_iff).trans (A.valid.kernel v (A.hotIncl U v x))
  }
  match_red v X x := by
    rw [A.subFrame_pre]
    exact A.match_red v _ (A.hotIncl U v x)

theorem d_sub (X) : (A.sub U h).d X = A.d (U.incl.map X) := by
  apply (WithBot.add_right_inj A.valid.lower).mp
  rw [A.d_add]
  have e := (A.sub U h).d_add X
  change _ + K.d A.label ((A.subFrame U).pre ⊥) = K.d A.label ((A.subFrame U).pre X) at e
  rwa [A.subFrame_bot,A.subFrame_pre] at e

theorem arrow_incl [K.Law] :
    (A.sub U h).Arrow A U.incl (fun v => (F.red v U).incl) :=
  ⟨_,_,Law.id A.label,fun x => ⟨A.numIncl U x,rfl,rfl⟩,
    fun v x => ⟨A.hotIncl U v x,rfl,rfl⟩⟩

end Chart
end Kit
end WC
end OAI.NumberTheory.ShaFiniteness
