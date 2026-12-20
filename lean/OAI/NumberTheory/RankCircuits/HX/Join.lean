/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.SumHom

/-!
# Hyperfinite joins of subspaces
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I : NSA.Obj.{0}} [G.Small I]
variable {X Y Z : C.Obj} {A B : I → C.Obj}


open Classical in
def Obj.Sub.join (U : I → X.Sub) : X.Sub :=
  if Legal U then (Hom.codiag I X).image (pi U) else ⊤

scoped notation3 "⋁ₕ " (...) ", " r:60:(scoped f => Obj.Sub.join f) => r

namespace Obj.Sub

@[legal] theorem legal_join : Legal (@join G kx C) := by
  legal_intro T I hI m hm X hX U hU
  simp only [join,ite_eq_left (hU.legal _)]
  legal

variable {U V : I → X.Sub}

theorem join_eq (hU : Legal U := by legal) :
    (⋁ₕ i, U i) = (Hom.codiag I X).image (pi U) :=
  ite_eq_left hU

@[hx_mem] theorem mem_join [s.q.Small I] {x : X.El s}
    (hU : Legal U := by legal) :
    x ∈ₕ (⋁ₕ i, U i) ↔
      ∃ y : I → X.El s, Legal y ∧ (∀ i, y i ∈ₕ U i) ∧ (∑ₑ i, y i) = x := by
  rw [join_eq,Hom.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.eval,by legal,eval_mem hy, El.sum_eval y⟩
  · rintro ⟨y,hy,k,rfl⟩
    exact ⟨El.pi y, by simp (disch := licit) [k], rfl⟩


theorem le_join (U : I → X.Sub) (i : I) : U i ≤ ⋁ₕ j, U j := by
  by_cases hU : Legal U
  · rw [join_eq]
    intro s x hx
    exact Hom.mem_image.mpr ⟨Hom.single (fun _ => X) i x,
      (Hom.single_mem_pi ..).mpr hx, Hom.codiag_single i x⟩
  rw [join, ite_eq_right hU]
  exact le_top

theorem join_leAt_iff [s.q.Small I] {W : X.Sub}
    (hU : Legal U := by legal) :
    (⋁ₕ i, U i) ⊆[s] W ↔ ∀ i, U i ⊆[s] W := by
  refine ⟨fun h i _ hx => h (le_join U i hx), ?_⟩
  intro h x hx
  obtain ⟨y,hy,k,rfl⟩ := (mem_join ..).mp hx
  exact W.sum_mem (fun i => h i (k i))

theorem join_le_iff {W : X.Sub}
    (hU : Legal U := by legal) :
    (⋁ₕ i, U i) ≤ W ↔ ∀ i, U i ≤ W := by
  simpa using join_leAt_iff (s := ⊤) (W := W) hU

theorem join_le {W : X.Sub} (h : ∀ i, U i ≤ W)
    (hU : Legal U := by legal) :
    (⋁ₕ i, U i) ≤ W :=
  (join_le_iff hU).mpr h

theorem join_mono (h : ∀ i, U i ≤ V i) (hU : Legal U := by legal) :
    (⋁ₕ i, U i) ≤ ⋁ₕ i, V i :=
  join_le fun i => (h i).trans (le_join V i)


theorem sum_mem_join [s.q.Small I] {x : I → X.El s}
    (h : ∀ i, x i ∈ₕ U i) (hx : Legal x := by legal) :
    (∑ₑ i, x i) ∈ₕ (⋁ₕ i, U i) :=
  sum_mem _ fun i => le_join U i (h i)

@[simp] theorem join_bot : (⋁ₕ _ : I, (⊥ : X.Sub)) = ⊥ := by
  rw [eq_bot_iff,join_le_iff]; simp

theorem join_sup (hU : Legal U := by legal) (hV : Legal V := by legal) :
    (⋁ₕ i, (U i ⊔ V i)) = (⋁ₕ i, U i) ⊔ (⋁ₕ i, V i) := by
  apply eq_of_forall_ge_iff
  simp (disch := licit) [join_le_iff, forall_and]

theorem pi_eq_join {U : ∀ i, (A i).Sub}
    (hA : Legal A := by legal) (hU : Legal U := by legal) :
    pi U = ⋁ₕ i, (Hom.single A i).image (U i) := by
  apply le_antisymm
  · rw [le_iff]
    intro x hx; rw [← El.sum_single_eval x]
    exact sum_mem_join fun i => Hom.mem_image_of_mem _ (eval_mem hx i)
  · rw [join_le_iff]
    intro i; rw [Hom.image_le,Hom.preimage_single_pi]


theorem pi_sup {U V : ∀ i, (A i).Sub}
    (hA : Legal A := by legal) (hU : Legal U := by legal) (hV : Legal V := by legal) :
    pi (fun i => U i ⊔ V i) = pi U ⊔ pi V := by
  simp (disch := licit) [pi_eq_join,Hom.image_sup,join_sup]

end Obj.Sub

namespace Hom
open Obj

theorem image_join (f : X ⟶ₕ Y) {U : I → X.Sub}
    (hU : Legal U := by legal) :
    f.image (⋁ₕ i, U i) = ⋁ₕ i, f.image (U i) := by
  apply eq_of_forall_ge_iff
  simp (disch := licit) [image_le, Sub.join_le_iff]

theorem image_copi_pi {U : ∀ i, (A i).Sub} {f : ∀ i, A i ⟶ₕ X}
    (hA : Legal A := by legal) (hf : Legal f := by legal) (hU : Legal U := by legal) :
    (copi f).image (Sub.pi U) = ⋁ₕ i, (f i).image (U i) := by
  simp (disch := licit) [Sub.pi_eq_join,image_join,← image_comp]

theorem preimage_pi_pi {U : ∀ i, (A i).Sub} {f : ∀ i, X ⟶ₕ A i}
    (hA : Legal A := by legal) (hf : Legal f := by legal) (hU : Legal U := by legal) :
    (pi f).preimage (Sub.pi U) = ⋀ₕ i, (f i).preimage (U i) := by
  ext; simp (disch := licit)


theorem ker_pi {f : ∀ i, X ⟶ₕ A i}
    (hA : Legal A := by legal) (hf : Legal f := by legal) :
    (pi f).ker = ⋀ₕ i, (f i).ker := by
  simpa using preimage_pi_pi (U := fun _ => ⊥) hA hf (by legal)

theorem range_copi {f : ∀ i, A i ⟶ₕ X}
    (hA : Legal A := by legal) (hf : Legal f := by legal) :
    (copi f).range = ⋁ₕ i, (f i).range := by
  simpa (disch := licit) using image_copi_pi (U := fun _ => ⊤) hA hf (by legal)

end Hom

namespace Obj.Sub

theorem lift_join {T : NSA.Obj} [Testable T]
    {J : T → NSA.Obj.{0}} [∀ t, G.Small (J t)] [∀ t, s.q.Small (J t)]
    {A : T → C.Obj} (U : ∀ t, J t → (A t).Sub) (x : ∀ t, (A t).El s)
    (h : ∀ t, x t ∈ₕ (⋁ₕ i, U t i))
    (hJ : Legal J := by legal) (hA : Legal A := by legal)
    (hU : Legal U := by legal) (hx : Legal x := by legal) :
    ∃ y : ∀ t, J t → (A t).El s, Legal y ∧
      ∀ t, (∀ i, y t i ∈ₕ U t i) ∧ (∑ₑ i, y t i) = x t := by
  obtain ⟨y,hy,k⟩ := Hom.lift_image (fun t => Hom.codiag (J t) (A t))
    (fun t => pi (U t)) x (fun t => by rw [← join_eq]; exact h t)
  exact ⟨fun t i => (y t).eval i, by legal, fun t =>
    ⟨eval_mem (k t).1,(El.sum_eval _).trans (k t).2⟩⟩

end Obj.Sub
end OAI.NumberTheory.RankCircuits.HX
