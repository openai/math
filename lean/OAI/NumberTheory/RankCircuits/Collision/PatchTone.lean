/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Hue
public import OAI.NumberTheory.RankCircuits.Collision.Toggle
public import OAI.NumberTheory.RankCircuits.Collision.Patch

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

variable {R} {r : Grove} {S : Session R r}

namespace Pickup
variable {n : ℤ} {s : Slot} {V : z.main.H.Obj} {c : Car V}
variable (A : Pickup S n s c)

open Pas

namespace Patch
variable {A} {K : Deck z r.p V} (p : A.Patch K)

/-- Anchor the patch at tag i. -/
def key (K : Deck z r.p V) (F : Cab z) (χ : Color) (i : ℤ) :=
  K.unit (z.main.retag (-(std i)) (z.main.atPrime r.p (F.ink χ)))

include p

lemma anchor (χ) : A.Wire (F.twist χ s) (key K F χ n) := by
  apply p.wire (F.ink_ready χ).cheap (F.twist_hom A.live χ) ((F.unit_ink χ r.p).retag _)
  rw [← z.main.retag_add_tag,add_neg_cancel,z.main.retag_zero_tag]

variable {i : ℤ} {χ : Color} (k : ℕ) (hc : Allowed z χ) (e : i + k = n)
include hc e

omit p in
include S in
private lemma tag :
    z.main.retag (std n) (z.main.retag (-(std i)) (z.main.atPrime r.p (F.ink χ))) =
      z.main.atPrime r.p (F.ink χ * z.main.vert (F.batonMat (twang χ r.prime k))) := by
  rw [← z.main.retag_add_tag,show std n + -(std i) = std (k:ℤ) by rw [← e]; standardize; omega]
  exact F.retag_ink hc S.hp k



lemma even (h : Even k) : A.Wire (F.twist χ s) (key K F χ i) := by
  apply p.wire (F.ink_ready χ).cheap (F.twist_hom A.live χ) ((F.unit_ink χ r.p).retag _)
  rw [tag (S:=S) k hc e, twang_even _ _ h, F.batonMat_false,z.main.vert_one]
  apply congrArg
  have f := z.main.finite
  standardize with f
  let := @Fintype.ofFinite _ f
  let := (fun {I : Type} (_ : Finite I) => Classical.typeDecidableEq I) f
  exact mul_one _


lemma cable : A.Cable χ (key K F χ i) (pass (twang χ r.prime k)) := by
  let w := twang χ r.prime k
  let v := toggle (F.board s) w
  have m := F.venue (s:=s) (by trop [R.good A.sector])
  have t (X : Stage.Reindex → (z.main.X s).Flag) (b : Book gS (F.board s) X) :
      Unison ((F.twist χ s).move (X (iid lane))) ((F.twist χ s * v).move (X (pass w))) := by
    rw [← Flag.smul_eq, ← Flag.smul_eq,mul_smul]
    exact (m.plays w b).move (F.twist χ s)
  refine ⟨F.twist χ s * v,?_,t (fun _ => R.y s) (R.y_file A.sector).book, fun P => t (R.vote P s) (R.vote_book A.sector P)⟩
  have hv : v.hom = z.main.br s (z.main.vert (F.batonMat w)) := m.toggle_hom w
  have a := (F.ink_ready χ).cheap
  have b : z.main.CheapB (z.main.vert (F.batonMat w)) :=
    (z.main.cheapB_vert _).mpr (z.hawser.cheap (P:=F.batonZ w) (by trop only [F.batonZ_ht w]))
  refine p.wire (a.mul b) ?_ ((F.unit_ink χ r.p).retag _) (tag (S:=S) k hc e)
  change (F.twist χ s).hom.comp v.hom = _
  rw [F.twist_hom A.live χ,hv,z.main.br_mul A.live a b]

end Patch
end Pickup
end OAI.NumberTheory.RankCircuits.Collision
