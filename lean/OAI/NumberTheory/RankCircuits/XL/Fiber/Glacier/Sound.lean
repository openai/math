module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Anchor
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Extend
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Model
public import OAI.NumberTheory.RankCircuits.XL.Auto.Dense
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

/-! Movement between adelic and connected actions via sampling away. -/

variable (W) in
/-- Compatibility of the rational and Galois actions with the pair action.
Also ask for trivial action by rational scalars. -/
structure Sound : Prop where
  gal (a : Link) (x : Sect W) (g : GA) :
    (a.base • x) (a.ga * g) = a • x g
  rat (a : Link) (γ : QG) : a.ga = irat γ → a.base = 1 →
    ∀ w : W, γ • w = a • w
  center (u : ℚˣ) (w : W) : QG.scalar u • w = w

namespace Sound

variable (s : Sound W)
include s

lemma carry (a : Link) (e : a.base = 1) (x : Sect W) (g) :
    x (a.ga * g) = a • x g := by
  rw [← s.gal, e, one_smul]

lemma pair (hg : evG q g = 1) (x : Sect W) (a : Link)
    (k : Gq q) (e : a.ga = hereG q k) :
    (hereG q k • a.base • x) g = a • x g := by
  have c : Commute g (hereG q k) :=
    commute_hereG _ (by rw [hg]; exact Commute.one_left _)
  rw [Sect.shift_apply, c.eq, ← e, s.gal]

lemma at_slot (hg : evG q g = 1) (x : Sect W) (k hk) :
    (hereG q k • x) g = slot q k hk • x g := by
  rw [← s.pair hg x _ k rfl, slot_base, one_smul]

lemma at_tab (hg : evG q g = 1) (x : Sect W) (k hk) :
    (hereK q k • x) g = tab q k hk • x g := s.at_slot hg x _ _

lemma at_double (hg : evG q g = 1) (x : Sect W) (t ht) :
    (double q t x) g = bow q t ht • x g :=
  s.pair hg x (bow q t ht) (kin q (mirror q t)) rfl

lemma at_skid (hg : evG q g = 1) (x : Sect W) :
    ((arm q)⁻¹ • loc q (glide q) • x) g = skid q • x g := by
  rw [arm, ← map_inv]
  exact s.pair hg x (skid q) _ (by simp)

lemma held (hg : evG q g = 1) {U} (hx : Stable q U x) :
    Held q U (x g) := by
  intro k _ hk
  rw [← s.at_tab hg, hx k hk]

lemma held_top (hg : evG q g = 1) (hx : Stable q det.ker x) :
    Held q ⊤ (x g) :=
  fun k e _ => s.held hg hx k e e

lemma bound (hg : evG q g = 1) (hx : Inert q x) :
    Bound q (x g) := by
  obtain ⟨N, _, f⟩ := exists_fixed_full x
  refine ⟨N.factorization q, fun t ht l => ?_⟩
  rw [← s.at_double hg, double, hx t ht, f q _ l]

lemma echo (hg : evG q g = 1) (x : Sect W)
    (k e) (n : ℕ) :
    (echoTame q k n x) g =
      ∑ i ∈ Finset.range n, tie q (tau q) (tau_mem q) k e ^ i • x g := by
  rw [echoTame, Sect.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  let a := tie q (tau q) (tau_mem q) k e
  have ga : (a ^ i).ga = hereK q (k ^ i) := by
    rw [map_pow]
    exact map_pow (Duo.gaHom cyclHat) a i
  have base : (a ^ i).base = loc q (tau q) ^ i :=
    map_pow (Duo.baseHom cyclHat) a i
  rw [← base]
  exact s.pair hg x (a ^ i) (kin q (k ^ i)) ga

lemma centered
    (away : ∀ z ∈ Subgroup.center GA, evG q z = 1 → z • x = x) :
    Centered x := by
  refine centered_away (dense_qrat q) x away fun u => Sect.ext fun g => ?_
  rw [Sect.shift_apply, (Subgroup.mem_center_iff.mp (irat_scalar_center u) g),
      Sect.equiv, s.center]

end Sound

/-- Sections pointwise in a subgroup. -/
def field (J : AddSubgroup W) : AddSubgroup (Sect W) where
  carrier := {x | ∀ g, x g ∈ J}
  zero_mem' := fun _ => J.zero_mem
  add_mem' := fun hx hy g => J.add_mem (hx g) (hy g)
  neg_mem' := fun hx g => J.neg_mem (hx g)

omit [DistribMulAction Link W] [DistribMulAction GQ (Sect W)] in
lemma field_shift (hx : x ∈ field J) (g : GA) :
    g • x ∈ field J := fun _ => hx _

variable (s : Sound W)
include s

lemma Anchored.read (h : Anchored q J)
    (away : ∀ g, evG q g = 1 → x g ∈ J) :
    x ∈ field J := by
  refine detect_away (dense_qrat q) x (· ∈ J) ?_ away
  intro γ w hw
  let a : Link := ⟨irat γ, 1, by simp⟩
  rw [s.rat a γ rfl rfl]
  exact h.plain hw rfl

lemma Anchored.gal (h : Anchored q J) (hx : x ∈ field J) (t) :
    loc q t • x ∈ field J := by
  obtain ⟨k, e⟩ := dpos_surjective (cyclHat (loc q t))
  let a : Link := ⟨k, loc q t, e⟩
  intro g
  change (a.base • x) g ∈ J
  rw [← mul_inv_cancel_left a.ga g, s.gal]
  exact h a ⟨t, rfl⟩ _ (hx _)
