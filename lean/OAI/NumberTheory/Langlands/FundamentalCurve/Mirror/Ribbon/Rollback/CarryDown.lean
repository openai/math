module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Aerial
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Carry

/-! Transport under rollback. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


namespace Ribbon.Rollback

variable {C D : Ac.{0}} [Abel C] [Abel D] [Space C] [Space D]
variable {X : C} {Y : D} {S S' : Ribbon X} {T T' : Ribbon Y} {n : ℤ}
variable [Phases]

lemma carry (hs : S.Rollback S' n) (ht : T.Rollback T' n)
    {F : AF C D} (hf : Linear F) {v : Mor (F X) Y}
    (h : ∀ d u, (S.tape d u).Carry (T.tape d u) F v) (d u) :
    (S'.tape d u).Carry (T'.tape d u) F v := by
  intro x
  let B := S'.tape d u
  refine ht.mpr ⟨(h _ _).has (f:=fun s => B.val (n*s)) (fun y =>
    (hs.mp (B.read_mem y)).1) x, fun s l hl => ?_⟩
  have he : B.val (s+l) = multiplier d u l s • B.val s := by
    apply Mor.ext; intro y
    rw [Space.smul_apply]; exact (hs.mp (B.read_mem y)).2 _ hl
  change ((F.map (B.val (s+l))) ≫ₐ v) x = _
  rw [he,hf.map_smul,Space.smul_seq,Space.smul_apply]

end Ribbon.Rollback

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
