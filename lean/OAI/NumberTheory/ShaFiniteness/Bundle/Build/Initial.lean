module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Square

/-!
# Charts for raw labels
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


variable (K) [K.Law] (a : K.Label F)

@[implicit_reducible]
def initialFrame : K.Frame F.obj F.loc F.base where
  big := F
  label := a
  num := ⊤
  p := Cut.incl _
  q _ := Tower.Sub.incl _
  surj x := ⟨⟨x,trivial⟩,rfl⟩
  onto v :=
    ⟨fun _ hx => hx, fun x hx => ⟨⟨x,by rw [Law.red_top a]; trivial⟩,hx,rfl⟩⟩

theorem initial_pre (X) : (K.initialFrame a).pre X = X :=
  Obj.Hom.map_comap_of_surjective (K.initialFrame a).surj X

@[implicit_reducible]
def initial : K.Chart F where
  frame := K.initialFrame a
  valid := {
    upper := Law.good_top a
    lower := by rw [initial_pre,Law.d_bot]; simp
    kernel v x := by
      rw [initial_pre]
      change x.1 = 0 ↔ x.1 ∈ F.red v ⊥
      rw [Law.red_bot a]
      rfl
  }
  match_red v X x := by rw [initial_pre]; rfl

theorem d_initial (X) : (K.initial a).d X = K.d a X := by
  have h := (K.initial a).d_add X
  change _ + K.d a ((K.initialFrame a).pre ⊥) = K.d a ((K.initialFrame a).pre X) at h
  rwa [initial_pre,initial_pre,Law.d_bot,add_zero] at h

theorem has_chart : ∃ F, Nonempty (K.Chart F) := by
  obtain ⟨F,⟨a⟩⟩ := Law.has (K := K)
  exact ⟨F,⟨K.initial a⟩⟩

variable {K a}

theorem Arrow.initial {b : K.Label G} {f g} (h : K.Arrow a b f g) :
    (K.initial a).Arrow (K.initial b) f g := by
  refine ⟨f,g,h,fun x => ⟨⟨f x.1,trivial⟩,rfl,rfl⟩,fun v x => ?_⟩
  have hy : g v x.1 ∈ G.red v ⊤ := by rw [Law.red_top b]; trivial
  exact ⟨⟨g v x.1,hy⟩,rfl,rfl⟩

end Kit
end WC
end OAI.NumberTheory.ShaFiniteness
