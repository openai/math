module

public import OAI.NumberTheory.Langlands.Hyper.Family.Packets
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Fixed-label fibers

A presheaf presentation of lifts as used here has sheaf fibers with fixed label.
This passes to the probe generators in each degree (even with infinitely many probes).
So after association the fiber over a fixed label is still precisely this fiber:
a section over the label has local representatives with exactly that label;
once labels agree, equality locally is equality and we can glue.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {L : Type} [AddCommGroup L] [Module k L]
  {J : GrothendieckTopology C}

namespace Trial

variable (T : Trial k C L)

/-- All labels lift on the *same* cover. -/
def Abundant (J : GrothendieckTopology C) : Prop :=
  ∀ X, Loc J (X := X) fun Y _ => Function.Surjective (T.p Y)

/-- Over a fixed label we have a sheaf. -/
structure Fibers (J : GrothendieckTopology C) : Prop where
  glue (l) {X} (S : Sieve X) (hs : S ∈ J X)
    (y : ∀ ⦃Y⦄ (u : Y ⟶ X), S u → T.M.obj Y)
    (over : ∀ ⦃Y⦄ (u : Y ⟶ X) (h : S u), T.p Y (y u h) = l)
    (comp : ∀ ⦃Y Z⦄ (u : Y ⟶ X) (h : S u) (v : Z ⟶ Y),
      T.M.res v (y u h) = y (v ≫ u) (S.downward_closed h v)) :
    ∃! x, T.p X x = l ∧ ∀ ⦃Y⦄ (u : Y ⟶ X) h, T.M.res u x = y u h

variable {T} {X : C}

lemma Fibers.sep (h : T.Fibers J) {x y : T.M.obj X} (hp : T.p X x = T.p X y)
    (e : Loc J fun _ u => T.M.res u x = T.M.res u y) : x = y :=
  let ⟨S,hS,he⟩ := e
  (h.glue _ S hS (fun _ u _ => T.M.res u y) (fun _ u _ => T.natural u y)
    (fun _ _ _ _ _ => (T.M.res_comp ..).symm)).unique ⟨hp,he⟩ ⟨rfl, fun _ _ _ => rfl⟩

end Trial

namespace Family

variable {Q F : Type} [AddCommGroup Q] [Module k Q] [AddCommGroup F] [Module k F]
  (P : Family k Q F L) {T : Trial k C L}
  {X : C} [CharZero k]

lemma abundant (h : T.Abundant J) (X) :
    Loc J (X := X) fun Y _ => ∃ s : Q →ₗ[k] P.packets T Y,
      P.gr.Degree (P.packetGr T Y) 0 s ∧ ∀ q, P.label T (s q) = q := by
  refine (h X).mono fun Y _ hp => ?_
  obtain ⟨f,hf⟩ := (T.p Y).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  refine ⟨P.build T .id (P.b.compr₂ f) (fun q => (P.limited_b q).post f)
      (fun _ _ => LinearMap.congr_fun hf _),
    Grade.degree_zero_iff.mpr (fun t q => P.packets_ext T rfl (fun g =>
      congrArg f (P.balance t q g).symm)), fun _ => rfl⟩

lemma glue (h : T.Fibers J) {q i} (hq : P.gr.Homog i q)
    (S : Sieve X) (hs : S ∈ J X)
    (y : ∀ ⦃Y⦄ (u : Y ⟶ X), S u → P.packets T Y)
    (over : ∀ ⦃Y⦄ (u : Y ⟶ X) (g : S u), P.label T (y u g) = q)
    (deg : ∀ ⦃Y⦄ (u : Y ⟶ X) (g : S u), (P.packetGr T Y).Homog i (y u g))
    (comp : ∀ ⦃Y Z⦄ (u : Y ⟶ X) (g : S u) (v : Z ⟶ Y),
      P.res T v (y u g) = y (v ≫ u) (S.downward_closed g v)) :
    ∃! x, P.label T x = q ∧ (P.packetGr T X).Homog i x ∧
      ∀ ⦃Y⦄ (u : Y ⟶ X) g, P.res T u x = y u g := by
  choose z hz ez using fun f => (h.glue (P.b q f) S hs (fun _ u g => P.valF T (y u g) f)
    (fun _ u g => by rw [lift,over])
    (fun _ _ _ _ _ => by rw [← comp,valF_res])).exists
  let z' : F →ₗ[k] T.M.obj X := {
    toFun := z
    map_add' _ _ := h.sep (by simp [hz]) ⟨S,hs,fun _ u g => by simp [ez _ _ g]⟩
    map_smul' _ _ := h.sep (by simp [hz]) ⟨S,hs,fun _ u g => by simp [ez _ _ g]⟩
  }
  have gd : P.args.Single i z' := by
    intro t f
    change z _ = _ • z f
    refine h.sep (by rw [hz,map_smul,hz]; exact P.single_b hq t f) ⟨S,hs,fun _ u g => ?_⟩
    beta_reduce
    rw [ez _ _ g,map_smul,ez _ _ g]
    exact ((P.packet_homog T).mp (deg u g)).2 t f
  let x : P.packets T X := ⟨(q,⟨z',gd.limited⟩), hz⟩
  have ex {Y} (u : Y ⟶ X) g : P.res T u x = y u g :=
    P.packets_ext T (over u g).symm (fun f => ez f u g)
  refine ⟨x, ⟨rfl,(P.packet_homog T).mpr ⟨hq,gd⟩, @ex⟩, ?_⟩
  rintro x' ⟨hx,_,ex'⟩
  change P.label T x' = P.label T x at hx
  refine P.packets_ext T hx (fun f => h.sep (by rw [lift,lift,hx])
    ⟨S,hs,fun _ u g => ?_⟩)
  beta_reduce
  rw [← valF_res,← valF_res,ex' u g,ex u g]

end Family
end OAI.NumberTheory.Langlands.Hyper
