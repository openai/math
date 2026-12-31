module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Purse
import OAI.NumberTheory.Langlands.BUP.Summable.TakeCalc
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Uniform linear families of charges

Focus is the norm estimate at one (base) price; thus testing on each object
is continuous linear. The estimate passes to the (unscaled) ultraproduct
using Purse.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open Filter
open Catalog (family)
variable {ι E : Type} {L : Lab ι} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

structure Focused (A : Venue L) (k : ℝ) (x : E → A.C.Obj → ℂ) : Prop where
  add (u v : E) : x (u+v) = x u + x v
  smul (r : ℂ) (u : E) : x (r • u) = r • x u
  charge (u : E) : IsCharge (C := A.C.triCat) (x u)
  funds (u : E) : A.Funds L.base (k * ‖u‖) (x u)

lemma Focused.exists_test {A : Venue L} {k : ℝ} {x : E → A.C.Obj → ℂ}
    (h : A.Focused k x) (Y : A.C.Obj) :
    ∃ f : E →L[ℂ] ℂ, ∀ u, f u = x u Y := by
  let f : E →ₗ[ℂ] ℂ :=
    ⟨⟨fun u => x u Y, fun u v => congrFun (h.add u v) Y⟩,
      fun r u => congrFun (h.smul r u) Y⟩
  have q (u : E) : ‖f u‖ ≤ k * (A.P.fare L.base Y).m * ‖u‖ := by
    rw [mul_right_comm]
    exact h.funds u Y
  exact ⟨f.mkContinuous _ q, fun _ => rfl⟩

theorem focus_pool [Price.InitialAPI] [BookLaw]
    {I : Type} {U : UFrame I} {V : I → Venue L}
    (v : Crew U V) {k : ℝ} {x : ∀ i, E → (V i).C.Obj → ℂ}
    (h : ∀ᶠ i in U.f, (V i).Focused k (x i)) :
    (mix U V).Focused k (fun u => pool U V (fun i => x i u)) := by
  have b (u) : ∀ᶠ i in U.f, (V i).Funds L.base (k * ‖u‖) (x i u) :=
    h.mono fun _ a => a.funds u
  have p (u) : Purse U V L.base (fun i => x i u) :=
    ⟨h.mono fun _ a => a.charge u, _, b u⟩
  have s (u) : (family U V).bup.Summable (fun i => x i u) :=
    (p u).cash.summable v.stock.inPrint
  have e : (family U V).bup.Valid := v.stock.inPrint.valid
  constructor
  · intro u w
    exact (s _).take_add e (s u) (s w) (h.mono fun _ a => a.add u w)
  · intro r u
    exact (s _).take_smul e (s u) tendsto_const_nhds (h.mono fun _ a => a.smul r u)
  · intro u
    exact (s u).isCharge e
  · intro u
    exact (p u).funds v (L.tube_subset_ctube L.base_mem) (b u)

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
