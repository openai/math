module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Skate.Rewind
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Jumping

/-! # Fee landing by receipt jump -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac


-- Station composites.
set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {U : UFrame I} {F : Face} {m : T.Records}
  {c : Seal.Mode} {Y : Mint (bare x U F m).studio.heart}
  {w : (x.scene U F m).seed.Obj}
  {b : x.Buttons} {s : ℕ → ℕ}
  {X : (x.venue U c F m).C.Obj} {f : X ⟶ ((x.scene U F m).gen c).obj w}
  {P Q R : Paint x m}

variable {n : T.Records} {G : Face}
    {e : (x.scene U F m).seed.Map (x.scene U G n).seed}
    {t : Narrow x} {a : ℚ}

variable {σ : Type} [Fintype σ] {d : σ → ℕ}


namespace Skate

variable (k : Skate e t a d) {j : ℕ} (pr : (bare x U F m).Production F.cone j)


variable [CastLaw] [CanvasLaw]
  (v : Monocle t U G a n)
  {u : σ → ℚ}
  (z : (k.exhibit c w pr).slot u)
  {y : ℚ}

lemma fee_lands
    (val : Monocle.Val U G a n (k.ep.seat (w,y) (bundle d u)))
    {r : Receipts (x.machine n) (k.ep.seat (w,y) (bundle d u)).box}
    (vr : Receipts.Valid U r)
    (h : ∀ᶠ i in U.f, HEq
      (((t.duo G a n).hi y).claim r i)
      (P.claim (Office.forms _ (k.prj w (bundle d u)).box) i)) :
    Exhibit.Lands z P
      (v.fee val ≫ₐ ((k.bridge c w pr).links.iso w _ z.live).hom) := by
  have jmp := jumped_fee v val z.ok (k.ae pr w (bundle d u)) (k.ep.seat_yaw ..) vr h
  exact jmp

end Skate
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
