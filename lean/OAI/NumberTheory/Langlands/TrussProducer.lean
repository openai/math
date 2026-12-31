module

public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Truss
import OAI.NumberTheory.Langlands.UFrame.Reindex.RankedSplit

/-!
# Splitting flat steps

Application of `UFrame.Reindex.RankedSplit`: the flat-to-nested functor
matches coordinate representatives whenever they agree doubly almost
everywhere. In particular only almost all rows need to be admissible.
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands

open Filter
open scoped Ac

namespace ULPlan

universe u v
variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C) [Serre.Available.{max u v}]
variable (X Y : ∀ i, C i)

-- Even though the source and target use totalObj, we can
-- represent totalMap literally by f (up to HEq) in the good case.
private theorem exists_totalRep (f : ∀ i, Mor (X i) (Y i)) :
    ∃ g, P.totalMap X Y f = P.map _ _ g ∧ (P.ok X → P.ok Y → ∀ i, f i ≍ g i) := by
  by_cases h : P.ok X ∧ P.ok Y
  · rw [totalMap, dite_eq_left h, totalIso, totalIso]
    suffices aux : ∀ A B (e : A = P.obj X h.1) (d : B = P.obj Y h.2),
        ∃ g, (IsoA.ofEq e).hom ≫ₐ P.map (P.obj X h.1) (P.obj Y h.2) f ≫ₐ
          (IsoA.ofEq d).inv = P.map A B g ∧ (P.ok X → P.ok Y → ∀ i, f i ≍ g i) from aux _ _ _ _
    intro A B e d
    subst e d
    exact ⟨f, (Mor.aid_seq _).trans (Mor.seq_aid _), fun _ _ _ => HEq.rfl⟩
  · rw [totalMap, dite_eq_right h]
    exact ⟨fun _ => 0, (P.map_zero ..).symm, fun hx hy => (h ⟨hx, hy⟩).elim⟩

end ULPlan
namespace LatticeModifications.Heart

variable [Serre.Available.{0}]
  {I J : Type} {S : I → Type}
  {U : UFrame I} {V : ∀ i, UFrame (S i)} {W : UFrame J}
  (H : J → Heart) (π : (U.bind V).Reindex W)

local notation "C" => fun j => Heart.C (H j)
local notation "idx" => fun i k => π (Sigma.mk i k)
local notation "K" => fun i => H ∘ idx i
local notation "L" => fun i => step (V i) (K i)
local notation "P" => fun i => plan (V i) (K i)
local notation "Q" => plan U L
local notation "R" => plan W H
local notation "F" => π.rankedSplit C

-- The reindexing is admissible in a.e. row. And using any
-- fallbacks in the bad rows gives an admissible family for Q.
private theorem rows (x) (hx : (R).ok x) :
    (∀ᶠ i in U.f, (P i).ok (fun k => x (idx i k))) ∧
    (Q).ok (fun i => (P i).totalObj (fun k => x (idx i k))) := by
  have fl := U.ranked_flattening V (fun i k => C (idx i k))
  obtain ⟨A, h⟩ := fl.lift (π.ranked C ((R).obj x hx))
  have e : ∀ᶠ i in U.f, (A.rep i).rep = fun k => x (idx i k) := h.mono fun _ hi => funext hi
  refine ⟨e.mono (fun i hi => hi ▸ (P i).ok_rep _), ?_⟩
  apply (fl.outer _).mpr
  have m : (Q).mass (fun i => (P i).totalObj (fun k => x (idx i k))) = (Q).mass A.rep :=
    (Q).mass_congr (e.mono fun i hi => by
      rw [← hi]
      exact (P i).totalObj_eq _ ((P i).ok_rep (A.rep i)))
  exact ne_of_eq_of_ne m ((fl.outer _).mp ((Q).ok_rep A))

private theorem agrees (x) (hx : (R).ok x) :
    ∀ᶠ i in U.f, ∀ᶠ k in (V i).f, ((R).totalObj x).rep (idx i k) =
      ((P i).totalObj (fun k => x (idx i k))).rep k :=
  (rows H π x hx).1.mono fun i hi => .of_forall fun _ => by
    rw [(R).totalObj_eq x hx, (P i).totalObj_eq _ hi]
    rfl

private def charm (x) (hx : (R).ok x) :
    Clasp (H := L) F ((R).totalObj x) (fun i => (P i).totalObj (fun k => x (idx i k))) where
  ok := (rows H π x hx).2
  iso := π.splitEq C _ _ (agrees H π x hx)

/-- Flat-step splitting along any reindexing. -/
def truss : Truss U V W H (fun i k => π ⟨i, k⟩) where
  E := F
  scales := π.rankedSplit_scales C
  clasp := charm H π
  rel x y hx hy f := by
    -- Representatives g (flat) and w (row by row);
    -- split naturality needs g and w to agree HEq doubly a.e.
    obtain ⟨g, eg, hg⟩ := (R).exists_totalRep x y f
    choose w ew hw using fun i => (P i).exists_totalRep (fun k => x (idx i k))
      (fun k => y (idx i k)) (fun k => f (idx i k))
    rw [Clasp.rel_iff, eg, funext ew]
    refine π.splitEq_natural C _ _ (charm H π x hx).obj (charm H π y hy).obj
      (agrees H π x hx) (agrees H π y hy) _ w ?_
    filter_upwards [(rows H π x hx).1, (rows H π y hy).1] with i xi yi
    exact .of_forall fun k => (hg hx hy _).symm.trans (hw i xi yi k)

end LatticeModifications.Heart
end OAI.NumberTheory.Langlands
