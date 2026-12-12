module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.BettiTrivialization
public import OAI.NumberTheory.Transcendence.Geo.RET.Spec
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.PointMaps

import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize
import OAI.NumberTheory.Transcendence.Geo.RET.Components
import OAI.NumberTheory.Transcendence.Geo.An.Smooth

/-!
# Simultaneous Betti trivialization on an étale cover

Riemann existence gives a pointed cover on which the finite products of
the cohomology frame actions admit invariant sections.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

open AlgebraicGeometry CategoryTheory Curves Analytic Cell

variable {K : Type} [Field K]
  {X : SchFT K} {s : (Sp K).pt ℂ}

private lemma exists_etaleCover_preserving [IsAlgClosed K] [Countable K] [FiniteRET] [Smooth X.π]
    {F : X.pt s → Type} [∀ x, Finite (F x)] (T : PathAction F)
    {x : X.pt s} (a : F x) :
    ∃ (Y : SchFT K) (f : Y ⟶ X) (y : Y.pt s),
      Etale f.hom ∧ f.pt y = x ∧ ∃ b : ∀ z : Y.pt s, F (f.pt z),
        ∀ (z w) (p : πpath z w), T.act (p.map (mapComplexFiber f)) (b z) = b w := by
  have := CManifold.slc (X.pt s)
  obtain ⟨E, _, p, hp, ⟨i⟩⟩ := T.exists_finCovering
  have := Covering.t2Space hp.covering
  have := Covering.locallyPath hp.covering
  let e := i.e x a
  let D := connectedComponent e.val
  have : ConnectedSpace D :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hf := hp.comp (FinCovering.subtype (s := D) isClopen_connectedComponent)
  obtain ⟨Y,f,d,_,et,w⟩ := FiniteRET.algebraize_connected_source _ hf.proper hf.covering.isLocalHomeomorph
  let g (z : Y.pt s) := (d.symm z).val
  have r (z) : p (g z) = mapComplexFiber f z :=
    (congrFun w.symm _).trans (by rw [Function.comp_apply, d.apply_symm_apply]; rfl)
  refine ⟨Y,f,d ⟨_, mem_connectedComponent (x := e.val)⟩,et,
    (congrFun w _).trans e.property,fun z => i.symm.e (mapComplexFiber f z) ⟨g z, r z⟩,?_⟩
  intro z l q
  rw [i.symm.commutes]
  exact congrArg _ (Covering.monodromy_lift hp.covering (mapComplexFiber f) g
    (continuous_subtype_val.comp d.symm.continuous) r q)


variable {A : Cell (SFT X.X)} (ha : A.Stiff (SFT.anOver X.X) (.id _))
  (m : ℕ) (J : Set ℤ) (x : X.pt s)

local notation "H" z:arg k:arg => A.HB (includeComplexFiber X z) (ZMod m) k

private def bettiFrameAction : PathAction (fun z : X.pt s => ∀ k : J, H z k ≃+ H x k) where
  act {z w} p :=
    let t (k : J) : H z k ≃+ H w k :=
      ((ha.comp (includeComplexFiber X)).tr (ZMod m) k p).toAddEquiv
    { toFun b k := (t k).symm.trans (b k)
      invFun b k := (t k).trans (b k)
      left_inv b := funext fun k => AddEquiv.ext fun u =>
        congrArg (b k) ((t k).symm_apply_apply u)
      right_inv b := funext fun k => AddEquiv.ext fun u =>
        congrArg (b k) ((t k).apply_symm_apply u) }
  act_trans p q b := by
    funext k
    dsimp only [Equiv.coe_fn_mk]
    rw [Stiff.tr_trans]
    rfl


public theorem exists_trivializingEtaleCover [HBFinite] [IsAlgClosed K] [Countable K] [FiniteRET] [Smooth X.π]
    [NeZero m] [Finite J] :
    ∃ (Y : SchFT K) (f : Y ⟶ X) (y : Y.pt s),
      Etale f.hom ∧ f.pt y = x ∧
      ∀ k ∈ J, Nonempty (BettiTrivialization A (SFT.anOver X.X) _ (ZMod m)
        (ha.comp (mapIntoComplexPoints (s := s) f)) k) := by
  have fin (z : X.pt s) (k : ℤ) : Finite (H z k) :=
    Module.finite_of_finite (ZMod m)
  have tf (z : X.pt s) (k : J) : Finite (H z k ≃+ H x k) :=
    Finite.of_injective _ DFunLike.coe_injective
  obtain ⟨Y,f,y,et,yx,b,r⟩ := exists_etaleCover_preserving (bettiFrameAction ha m J x) (x := x)
    (fun _ => AddEquiv.refl _)
  refine ⟨Y,f,y,et,yx,fun k hk => ⟨⟨.of (H x k), fin x k,fun z => b z ⟨k,hk⟩,?_⟩⟩⟩
  intro z w p u
  have e := congrFun (r z w p).symm ⟨k,hk⟩
  let t := (ha.comp (includeComplexFiber X)).tr (ZMod m) k (p.map (mapComplexFiber f))
  rw [e]
  exact congrArg (b z ⟨k,hk⟩) ((congrArg t.symm
    (LinearEquiv.congr_fun ((ha.comp (includeComplexFiber X)).tr_map (ZMod m) k (mapComplexFiber f) p).symm u)).trans
      (t.symm_apply_apply u))

end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale
