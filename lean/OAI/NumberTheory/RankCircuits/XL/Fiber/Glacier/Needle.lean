module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Spring
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

open Auto.GL2

variable {q : Primes}
variable {W : Type} [AddCommGroup W] [DistribMulAction Link W]
variable [DistribMulAction QG W] [DistribMulAction GQ (Sect W)]
variable {x : Sect W} {g : GA}
variable {R C J : AddSubgroup W} {b : ℕ} {w : W}
variable (h : Shelf q R C b)

/-!
## Globalizing reads
-/

namespace Shelf

section
omit [DistribMulAction Link W] [DistribMulAction GQ (Sect W)]

variable (q R) in
/-- Sample away arguments with values modulo `R`. -/
def needle : Sect W →+ ({g // evG q g = 1} → W ⧸ R) where
  toFun x g := QuotientAddGroup.mk' R (x g.val)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma needle_zero : needle q R x = 0 ↔ ∀ g, evG q g = 1 → x g ∈ R := by
  rw [funext_iff, Subtype.forall]
  exact forall₂_congr fun g _ => QuotientAddGroup.eq_zero_iff (x g)

lemma needle_eq {y} (e : ∀ g, evG q g = 1 → x g - y g ∈ R) :
    needle q R x = needle q R y := by
  rw [← sub_eq_zero, ← map_sub]
  exact needle_zero.mpr e

end

variable (s : Sound W)
include h s

lemma r_detect (hx : x ∈ field C)
    (e : ∀ k, needle q R (hereK q k • x) = 0) :
    x ∈ field (ice q R C) := by
  refine h.ice_anchor.read s fun g hg => ⟨hx g, mem_invisible.mpr ?_⟩
  intro k _
  rw [← s.at_tab hg]
  exact needle_zero.mp (e k) g hg

variable (q R C) in
abbrev chips := needle q (moraine q (ice q R C))

lemma d_detect (hx : x ∈ field (ice q R C))
    (e : ∀ k, chips q R C (hereK q k • x) = 0) :
    x = 0 := by
  refine zero_away (dense_qrat q) _ fun g hg => h.edge_detect (hx g) ?_
  intro k _
  rw [← s.at_tab hg]
  exact congrFun (e k) ⟨g,hg⟩

omit s h [DistribMulAction GQ (Sect W)] in
lemma chips_at (x : Sect W) (g) :
    chips q R C x g = edge q (ice q R C) (x g.val) := rfl

lemma d_turn (hx : x ∈ field (ice q R C)) :
    chips q R C (hereG q turn • x) = -chips q R C x := by
  funext g
  rw [Pi.neg_apply, chips_at, chips_at, s.at_slot g.2 _ turn (by simp)]
  exact h.ice_anchor.edge_turn (hx g.val)

lemma d_manin (hx : x ∈ field (ice q R C)) (z w) (e : z*w = 1) :
    chips q R C (hereG q (upper z) • x) + chips q R C (hereG q (lower w) • x) =
    chips q R C x := by
  funext g
  rw [Pi.add_apply, chips_at, chips_at, chips_at,
      s.at_slot g.2 _ (upper z) (by simp), s.at_slot g.2 _ (lower w) (by simp)]
  exact h.ice_anchor.edge_split (hx g.val) z w e

variable [SMulCommClass GA GQ (Sect W)]

/-- From the connected specification to the adelic model. -/
lemma model : Nonempty (Model q (Sect W)) := by
  obtain ⟨f, hf, low⟩ := h.spring s
  obtain ⟨k, ord, torus⟩ := h.band s
  refine ⟨{
    b := b
    pos := h.pos
    φ := glide q
    isFr := glide_adjust q
    C := field C
    J := field (ice q R C)
    R := {g // evG q g = 1} → W ⧸ R
    D := {g // evG q g = 1} → W ⧸ moraine q (ice q R C)
    r := needle q R
    d := chips q R C
    r_detect _ := h.r_detect s
    r_upper := ?_
    r_double := ?_
    r_fr := ?_
    j_shift hx := field_shift hx
    j_loc hx := h.ice_anchor.gal s hx
    d_detect _ := h.d_detect s
    d_turn _ := h.d_turn s
    d_manin _ := h.d_manin s
    d_double := ?_
    d_fr := ?_
    spherical _ := h.spherical s
    differences := h.alt s
    wild t ht _ := h.surge s t ht
    band := k
    band_order := ord
    torus := torus
    lower := f
    runoff := hf
    match_lower := ?_
  }⟩
  · intro x z
    refine needle_eq fun _ hg => ?_
    rw [s.at_slot hg _ (upper z) (by simp)]
    exact h.r_upper _ z
  · intro x t ht
    refine needle_eq fun _ hg => ?_
    rw [s.at_double hg x t ht]
    exact h.r_inertia _ t ht
  · intro x
    rw [← map_nsmul]
    refine needle_eq fun _ hg => ?_
    rw [s.at_skid hg]
    exact h.r_froben _
  · intro x hx t ht
    funext g
    rw [chips_at, chips_at, s.at_double g.2 x t ht]
    exact h.ice_anchor.edge_bow (hx g.val) t ht
  · intro x hx
    funext g
    rw [Pi.smul_apply, chips_at, chips_at, s.at_skid g.2]
    exact h.ice_anchor.edge_skid (hx g.val)
  · intro x hx
    rw [← map_nsmul]
    exact needle_eq (low x hx)
