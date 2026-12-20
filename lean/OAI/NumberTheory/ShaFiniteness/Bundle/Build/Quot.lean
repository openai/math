module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Square

/-!
# Tightening the denominator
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

@[implicit_reducible]
def quotFrame : K.Frame (F.quot U).obj (F.quot U).loc (F.quot U).base where
  big := A.big
  label := A.label
  num := A.num
  p := U.proj.comp A.p
  q v := (F.red v U).proj.comp (A.q v)
  surj := U.proj_surjective.comp A.surj
  onto v := by
    refine ⟨fun _ hx => ⟨_,(A.onto v).sends hx,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := (A.onto v).lift _ hy
    exact ⟨x,hx,rfl⟩

theorem quotFrame_pre (X) : (A.quotFrame U).pre X = A.pre (U.proj.comap X) := rfl

theorem quotFrame_bot : (A.quotFrame U).pre ⊥ = A.pre U := by
  rw [A.quotFrame_pre,Obj.Hom.comap_bot,Cut.ker_proj]

@[implicit_reducible]
def quot (h : A.d U ≠ ⊥) : K.Chart (F.quot U) where
  frame := A.quotFrame U
  valid := {
    upper := A.valid.upper
    lower := by rw [A.quotFrame_bot]; exact (A.good_iff U).mp h
    kernel v x := by
      rw [A.quotFrame_bot]
      exact (Tower.Sub.proj_eq_zero ..).trans (A.match_red v U x)
  }
  match_red v X x := by
    have le : U ≤ U.proj.comap X := by simpa using U.proj.comap_mono (bot_le (a := X))
    exact (Tower.Sub.proj_mem_quotSub (h := F.red_mono v le) ..).trans
      (A.match_red v (U.proj.comap X) x)

variable (h : A.d U ≠ ⊥)

theorem d_quot (X) : (A.quot U h).d X + A.d U = A.d (U.proj.comap X) := by
  apply (WithBot.add_right_inj A.valid.lower).mp
  rw [add_assoc,A.d_add,A.d_add,← A.quotFrame_bot U]
  exact (A.quot U h).d_add X

theorem arrow_proj [K.Law] :
    A.Arrow (A.quot U h) U.proj (fun v => (F.red v U).proj) :=
  ⟨_,_,Law.id A.label,fun x => ⟨x,rfl,rfl⟩,fun _ x => ⟨x,rfl,rfl⟩⟩

end Chart
end Kit
end WC
end OAI.NumberTheory.ShaFiniteness
