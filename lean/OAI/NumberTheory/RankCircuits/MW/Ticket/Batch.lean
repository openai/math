/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Ticket.Diamond
public import OAI.NumberTheory.RankCircuits.MW.Past

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj
set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {G : Scale}
namespace Book

variable {κC : HX.Sig G} {C : HX G κC} {B : Book C} {X Y Z : C.Obj} {T : C.Obj}

open Tally IPred

namespace Label
open Ticket

variable {I : NSA.Obj.{0}} [G.Small I]

/-- Batch independence inequality. -/
def Batch (a : B.Label X) (b : I → B.Label X) : Prop :=
  ∀ {W}, a.Cheap W → ∀ P,
    (Scale.sum fun i => (a.cut W).m (P ⊔ (b i).cut ⊤)) ≤ₐ[B.r] (a.cut W).m P

/-- Batch construction by scheduling diamonds. Here `c s` will shrink the
lattice by the *sum* of the shrinks indexed by `s`. -/
theorem batch
    (small : G.res (hcard I) ≼ₐ[B.r] 1)
    {a : B.Label X} {b : I → B.Label X} (c : IPred I → B.Label X)
    (sq : ∀ s (i : I), i ∉ s → ∃ p, a.Diamond (b i) (c s) (c (plus i s)) p)
    (lb : Legal b := by legal) (lc : Legal c := by legal) :
    a.Batch b := by
  intro W h P

  calc
    _ ≤ₐ[B.r] (a.cut W).m (P ⊔ (c fullP).cut ⊤) - (a.cut W).m (P ⊔ (c emptyP).cut ⊤) := by
      rw [← telescope (fun s => (a.cut W).m (P ⊔ (c s).cut ⊤))]
      focus_sum
      intro i
      obtain ⟨p,k⟩ := sq _ i (not_past i)
      trop only [k.two h P]
    _ ≤ₐ[B.r] _ := by
      trop only [m_nn (a.cut W) (P ⊔ (c emptyP).cut ⊤),
        diminish (a.cut W) (sub₁ (P := P) (Q := (c fullP).cut ⊤))]

theorem Batch.step
    (small : G.res (hcard I) ≼ₐ[B.r] 1)
    {a : B.Label X} {b : I → B.Label X} (batch : a.Batch b)
    {s : B.Label Y} {f} (h : s.Arrow a f)
    (D : Y.Sub) (U : X.Sub) (V : I → X.Sub)
    (pay : a.Cheap (f.pass D U))
    (test : ∀ i, s.send D f ≤ a.cut (V i) ⊔ (b i).cut ⊤)
    (lb : Legal b := by legal) (lv : Legal V := by legal) :
    s.d D - s.d (f.stop D U) ≤ₐ[B.r]
      a.d (f.pass D U) - a.d U -
      Scale.sum (fun i => a.pen (b i) (V i) (f.pass D U) - a.pen (b i) (V i) U) := by
  trop only [summed[Scale.sum] (fun i => charge_inc (f.le_pass D U) (test i)),
    batch pay (s.send D f ⊔ a.cut U), h.defect D U]


theorem Batch.discounts
    (small : G.res (hcard I) ≼ₐ[B.r] 1)
    {a : B.Label X} {b : I → B.Label X} (batch : a.Batch b)
    (sa : a.Solid)
    (p : I → G.R) (drop : ∀ i, a.Drop (b i) (p i))
    {V U : X.Sub} (v : a.Cheap V) (u : a.Cheap U)
    (lb : Legal b := by legal) (lp : Legal p := by legal) :
    Scale.sum (fun i => p i * B.leak U V - a.pen (b i) V U) ≤ₐ[B.r]
      a.d (U ⊓ V) + a.d (U ⊔ V) - (a.d U + a.d V) := by
  trop only [summed[Scale.sum] (fun i => (drop i).defect v u),
    batch (sa.sup u v) (a.cut U ⊔ a.cut V), a.join_defect U V]

end Label
end Book
end OAI.NumberTheory.RankCircuits.MW
