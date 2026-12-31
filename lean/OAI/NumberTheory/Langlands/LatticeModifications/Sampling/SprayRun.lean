module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SprayTrack
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Nozzle.NozzleLift

/-! # Running a projected family of curves -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open Filter _root_.CategoryTheory Wall AG

variable {G : Ground} {F : FieldOver G}
  {ι σ : Type} {l : Filter ι} {C : ι → Fount F}
  {L : Type} [CommRing L] [Algebra G.k L]
  {A : G.Alg} {v : σ → A}
  {D : ι → Fount F}

def drizzle (f : ∀ i, (C i).Cover (D i)) :
    (∀ i, (C i).B) →ₐ[G.k] (∀ i, (D i).B) :=
  AlgHom.pi fun i => ((f i).move.restrictScalars G.k).comp (Pi.evalAlgHom G.k _ i)

lemma drizzle_mild (f : ∀ i, (C i).Cover (D i)) {x} (h : Mild l x) :
    Mild l (drizzle f x) := h.mono (.of_forall fun i => (f i).move_le _)

lemma Mist.down {ψ : L →ₐ[G.k] (∀ i, (C i).B)} {s : Set L}
    (h : Mist s l ψ) (f : ∀ i, (C i).Cover (D i)) : Mist s l ((drizzle f).comp ψ) where
  mild a := drizzle_mild f (h.mild a)
  inv d hd := by
    obtain ⟨y,m,e⟩ := h.inv d hd
    exact ⟨_,drizzle_mild f m,by rw [AlgHom.comp_apply,←map_mul,e,map_one]⟩

namespace Nozzle

structure Aim (v : σ → A) (C : Fount F) where
  point : A →ₐ[G.k] F.K
  goal : σ → C.B
  center (u) : point (v u) = C.ev (goal u)
  tame (u) : Tame F (goal u)


def Aim.Hit {C D : Fount F} (r : Aim v C) (f : C.Cover D) (w : A →ₐ[G.k] D.B) : Prop :=
  (∀ a, D.ev (w a) = r.point a) ∧ (∀ u, w (v u) = f.move (r.goal u))

variable [Finite σ] (N : Nozzle v)
open MvPolynomial

private lemma launch {C : Fount F} (r : Aim v C) :
    ∃ D, ∃ f : C.Cover D, ∃ y : N.box →ₐ[G.k] D.B,
      (∀ b, D.ev (y b) = r.point (N.map b)) ∧
      (∀ u, y (N.g (X u)) = f.move (r.goal u)) := by
  obtain ⟨D,_,g,y,z,fin,inj,h,e,a,b⟩ := N.through_curve C.curve C.z r.goal (r.point.comp N.map)
    (fun i => by rw [AlgHom.comp_apply,N.over,aeval_X]; exact r.center _) r.tame
  exact ⟨⟨D,h,z⟩,⟨g,fin,inj,e⟩,y,a,b⟩


lemma run (r : ∀ i, Aim v (C i)) {x : A →ₐ[G.k] L} {s}
    (shield : N.Shield x s) (g : ∀ i, L →ₐ[G.k] (C i).B)
    (mist : Mist s l (AlgHom.pi g))
    (center : ∀ a, Slight l (fun i => (r i).point a - (C i).ev (g i (x a))))
    (proj : ∀ u, Slight l (fun i => (r i).goal u - g i (x (v u)))) :
    ∃ D : ι → Fount F, ∃ f : ∀ i, (C i).Cover (D i), ∃ w : ∀ i, A →ₐ[G.k] (D i).B,
      (∀ᶠ i in l, (r i).Hit (f i) (w i)) ∧
      ∀ a, Slight l (fun i => w i a - (f i).move (g i (x a))) := by
  choose D f y z k using fun i => launch N (r i)
  have m := mist.down f
  obtain ⟨w,e,h⟩ := N.climb x m (AlgHom.pi y) (N.track x shield m _ (fun u => by
    apply (proj u).mono
    refine Eventually.of_forall fun i => ?_
    change ‖y i _ - (f i).move _‖ ≤ _
    rw [k,←map_sub]
    exact (f i).move_le _) (fun b => by
      apply (center (N.map b)).congr
      refine Eventually.of_forall fun i => ?_
      change _ = (D i).ev (y i b - (f i).move _)
      rw [map_sub,z,(f i).center]
      rfl))
  let w' := fun i => (Pi.evalAlgHom G.k _ i).comp w
  refine ⟨D,f,w',e.mono ?_,h⟩
  intro i hi
  refine ⟨N.agree (((D i).ev.restrictScalars G.k).comp (w' i)) (r i).point ?_,?_⟩
  · intro b
    change (D i).ev (w (N.map b) i) = _
    rw [hi]
    exact z _ _
  · intro u
    rw [← show N.map (N.g (X u)) = v u by rw [N.over,aeval_X]]
    exact (hi _).trans (k _ _)

private lemma slight_pure {R : ι → Type} [∀ i, NormedCommRing (R i)] {x : ∀ i, R i} {i}
    (h : ‖x i‖ < 1) : Slight (pure i) x := by
  obtain ⟨t,l,r⟩ := exists_between h
  have p := (norm_nonneg _).trans_lt l
  exact ⟨_,neg_pos.mpr (Real.log_neg p r),eventually_pure.mpr
    (by rw [neg_neg,Real.exp_log p]; exact l.le)⟩

include N in
lemma flat {C : Fount F} (r : Aim v C) (x : A →ₐ[G.k] G.k)
    (center : ∀ a, ‖r.point a - algebraMap G.k F.K (x a)‖ < 1)
    (proj : ∀ u, ‖r.goal u - algebraMap G.k C.B (x (v u))‖ < 1) :
    ∃ D : Fount F, ∃ f : C.Cover D, ∃ w : A →ₐ[G.k] D.B,
      r.Hit f w ∧ ∀ a, ‖w a - algebraMap G.k D.B (x a)‖ < 1 := by
  let g := fun _ : Unit => Algebra.ofId G.k C.B
  obtain ⟨s,_,nz,h⟩ := N.shield x
  have m (a) : Mild (pure ()) (AlgHom.pi g a) :=
    .of_le (eventually_pure.mpr (C.Q.norm_constant_le _))
  have mist : Mist s (pure ()) (C := fun _ => C) (AlgHom.pi g) :=
    ⟨m,fun d hd => ⟨_,m d⁻¹,by rw [←map_mul,mul_inv_cancel₀ (show d ≠ 0 from
      fun e => nz (e ▸ hd)),map_one]⟩⟩
  obtain ⟨D,f,w,z,k⟩ := N.run (fun _ => r) h g mist (fun a => by
    apply slight_pure
    change ‖_ - (C.ev.restrictScalars G.k) (algebraMap _ _ _)‖ < _
    rw [AlgHom.commutes]
    exact center _) (fun _ => slight_pure (proj _))
  refine ⟨_,_,_,eventually_pure.mp z,fun a => ?_⟩
  rw [← ((f ()).move.restrictScalars G.k).commutes]
  exact eventually_pure.mp (k a).lt_one

end Nozzle
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
