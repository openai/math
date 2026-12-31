module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneLight
public import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.Price.Comparison
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.Probe.Show

/-! # Light measuring a boundary fare -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab _root_.CategoryTheory DG Probe

variable {ι κ σ : Type} {L : Lab ι}

/-- Interior detection by fares. -/
theorem shows_of_fare {C D : DGCat.{0}} [Stable C] [Stable D] {F : C ⟶ D}
    {p : Price C.triCat} {q : Price D.triCat} {r : ℝ}
    (reg : p.Regular) (r0 : 0 < r)
    (f : ∀ X, q.fare (F.obj X) = r • p.fare X) : F.Shows p q r := by
  have s : p.Strict q F.h 0 := by
    refine Price.Sends.strict_of_regular (K := r) ?_ F.exact reg
      (fun X => le_of_eq (congrArg Fare.m (f X)))
    have eq (X) (a) : q.r a (F.h.obj X) = r * p.r a X :=
      congrArg (fun x => Fare.r x a) (f X)
    constructor
    · intro t X u
      rw [sub_zero]
      exact q.ge_iff_r.mpr fun a g => by rw [eq, p.ge_iff_r.mp u a g, mul_zero]
    · intro t X u
      rw [add_zero]
      exact q.low_iff_r.mpr fun a g => by rw [eq, p.low_iff_r.mp u a g, mul_zero]
  exact ⟨r0, fun X => congrArg Fare.Z (f X),
    fun _ _ t => by simpa using s.high t,
    fun _ _ t => by simpa using s.low t⟩

namespace Light

variable {M N : Metal} [Fintype σ] {d : σ → ℕ} {V : Venue L}

/-- A ray realizes a particular fare at a particular position of the probe.
In use `z` lies in the *closed* tube, `w` in the open. -/
structure Pays (V : Venue L) (j : Light V.C M d)
    (z : ι → ℂ) (w : σ → ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  fare [PricingAPI] (m : M.Good) (X) :
    (M.tariff m d w).fare (j.obj X) = r • V.P.fare z X

namespace Pays

variable {j : Light V.C M d} {b : ℕ} {r s : ℝ} {z : ι → ℂ} {w : σ → ℂ}
  (h : Pays V j z w r)
include h

theorem glows (v : V.P.Bench b) (hz : z ∈ L.tube) :
    Glows j (V.P.price z) w r :=
  ⟨fun m => shows_of_fare (v.regular hz) h.pos
    (fun X => by rw [h.fare, v.fare_eq hz])⟩

theorem sends [PricingAPI] [Price.InitialAPI] (m : M.Good)
    (v : V.P.Bench b) (hz : z ∈ L.ctube)
    {x} (hx : x ∈ L.tube) :
    (V.P.price x).Sends (M.tariff m d w) j.h (4*b) := by
  have eq (X) (q) : (M.tariff m d w).r q (j.h.obj X) = r * (V.P.fare z X).r q :=
    congrArg (fun a => Fare.r a q) (h.fare m X)
  constructor
  · intro p X u
    exact (M.tariff m d w).ge_iff_r.mpr fun q g =>
      by rw [eq, v.fare_ge hx hz u q g, mul_zero]
  · intro p X u
    exact (M.tariff m d w).low_iff_r.mpr fun q g =>
      by rw [eq, v.fare_low hx hz u q g, mul_zero]

theorem comp {K : Lab κ} {A : Venue K} {F : A.C ⟶ V.C} {x}
    (a : A.P.Quotes V.P F.obj x z s) : Pays A (F ≫ j) x w (s * r) where
  pos := mul_pos a.pos h.pos
  fare m X := by
    calc
      _ = (M.tariff m d w).fare (j.obj (F.obj X)) :=
        Price.fare_iso _ ((F.hComp j).app X)
      _ = _ := by rw [h.fare, a.fare, mul_comm s r, mul_smul]

theorem post [ComparisonAPI] (hw : w ∈ upper) (m : M.Good)
    {F : M.C ⟶ N.C} (a : F.Shows M.price N.price s) :
    Pays V (Light.post j F) z w (r * s) where
  pos := mul_pos h.pos a.pos
  fare n X := by
    let G := F.diag (shape ℚ d)
    have g : G.Shows (M.tariff m d w) (N.tariff n d w) s :=
      shows_diag d m.complete n.complete a hw
    calc
      _ = (N.tariff n d w).fare (G.obj (j.obj X)) :=
        Price.fare_iso _ ((j.hComp G).app X)
      _ = _ := by rw [g.fare, h.fare, mul_comm r s, mul_smul]

end Pays
end Light
end OAI.NumberTheory.Langlands.LatticeModifications
