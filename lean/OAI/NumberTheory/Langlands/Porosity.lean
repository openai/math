module
public import OAI.NumberTheory.Langlands.Bay
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Ship
public import OAI.NumberTheory.Langlands.LatticeModifications.TicketLaw
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.DG.TwHull
import OAI.NumberTheory.Langlands.Price.Splice
import OAI.NumberTheory.Langlands.TriCat.StableOrth

/-! The sleeve veneer is cost-dense. Via Presents scripts/cuts. -/

public section
namespace OAI.NumberTheory.Langlands
open _root_.CategoryTheory
namespace Price.Display

variable {A B : TriCat.{0}} {P : Price A} {Q : Price B}
  {F : A ⥤ B}

private lemma arithmetic {x X Y K y k b c ε : ℝ}
    (h : K ≤ ε/(|b|+|c|+1)) (l : X ≤ Y+K) (r : Y ≤ X+K)
    (t : x ≤ y+k) (g : y ≤ c*Y) (e : k ≤ b*K) :
    x ≤ c*X + ε := by
  have eq : |Y-X| ≤ K := abs_le.mpr ⟨by linarith, by linarith⟩
  have kp := (abs_nonneg _).trans eq
  have bk := mul_le_mul_of_nonneg_right (le_abs_self b) kp
  have ck : c*(Y-X) ≤ |c| *K := by
    exact (le_abs_self _).trans (by rw [abs_mul]; gcongr : |c*(Y-X)| ≤ |c| *K)
  rw [le_div_iff₀ (by positivity)] at h
  linarith

lemma refine_bound (h : P.Display Q F)
    (dense : ∀ X (ε : ℝ), 0 < ε → ∃ Y, ∃ f : F.obj Y ⟶ X, Q.cost f ≤ ε)
    {y : B → ℝ} (add : ∀ ⦃X Y Z⦄, B.ext X Y Z → y Y ≤ y X + y Z)
    {b c : ℝ} (bd : ∀ X, y X ≤ b * Q.mass X)
    (good : ∀ Y, y (F.obj Y) ≤ c * P.mass Y) :
    ∀ X, y X ≤ c * Q.mass X := by
  intro X
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨Y, f, m⟩ := dense X (ε/(|b|+|c|+1)) (by positivity)
  have e := B.coneObj_ext f
  exact arithmetic m (Q.mass_triangle e) (Q.mass_triangle_left e) (add e)
    (by rw [h.mass]; exact good Y) (bd _)

end Price.Display

namespace Reservoir.River
open LatticeModifications DG

variable {I : Type} {R : River I} {U : UFrame I}
variable {κ : Type} {L : Lab κ} {z : κ → ℂ} {V : L.Venue}
variable {s : Performance V.C (R.thread U)} {h : Bay V s}
local notation "P" => V.P.price z

/-- The veneer is cost-dense in ambient station. -/
@[expose] def Bay.Porous (h : Bay V s) : Prop :=
  ∀ ⦃z⦄, z ∈ L.tube → ∀ X (ε : ℝ), 0 < ε →
    ∃ Y : h.veneer.C.Obj, ∃ f : Y.val ⟶ X, (V.P.price z).cost f ≤ ε

lemma Bay.Porous.refine_bound (p : h.Porous) (hz : z ∈ L.tube)
    {y : V.C.Obj → ℝ} (add : ∀ ⦃X Y Z⦄, V.C.triCat.ext X Y Z → y Y ≤ y X + y Z)
    {b c : ℝ} (bd : ∀ X, y X ≤ b * (P).mass X)
    (good : ∀ Y : h.veneer.C.Obj, y Y.val ≤ c * (h.veneer.P.price z).mass Y) :
    ∀ X, y X ≤ c * (P).mass X :=
  (h.skin.display hz).refine_bound (p hz) add bd good

end Reservoir.River
end OAI.NumberTheory.Langlands

end

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears.Ship
open Years Supply PIT Reservoir DG _root_.CategoryTheory Widen
open scoped Water
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {A : I → Cloud}
  [∀ i, QLinear (A i).C] {x : CloudYears K S A} {U : UFrame I} {F : Face} {m : S.Records}
  (h : x.Ship U F m)
include h

open Shuttle

lemma porous [TicketLaw] (w : Width) : (h.flotilla w).bay.Porous := by
  intro z hz Y ε he
  let b := (h.flotilla w).bay
  let j := (x.years w).matrix U F m
  obtain ⟨p, s, e⟩ := h.both w w
  obtain ⟨_, age⟩ := e.yr
  have g := age.gift
  refine Exists.imp (fun _ ⟨f, l⟩ => ⟨f, l.le⟩)
    ((b.skin.display hz).cost_dense (j := j) (g.whole hz) ?_ ?_ Y ε he)
  · obtain ⟨_, v⟩ := (h.sweet w).production
    exact (v.valid.ready.complete .direct hz).direct trivial
  · intro X
    refine ⟨⟨j.h.obj X, ?_⟩, Nonempty.intro (Iso.refl _)⟩
    refine tw.stable_of_terms (b.skin.stable.comap j.exact) X (fun i => ?_)
    obtain ⟨r⟩ := g.read
    let a := Shuttle.index (X.term i)
    exact b.skin.stable.via_iso (Graph.Rep.isoAt r a).symm
      ((h.flotilla w).sound (a, (0 : Idle)))

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears.Ship

end
