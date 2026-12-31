module

public import OAI.NumberTheory.Langlands.LatticeModifications.Airspace.Ink
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Swivel.Roster

/-!
# Posting in the stationary case

Exact pair coupon equals the sticker quote on tickets; roster matches
on home poses already (before limits). Uniform raw boundedness from
the same fact; the bid is therefore the posted coupon.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Airspace

open Worth Wall Wall.Duo Scene Campaign Filter _root_.Topology FieldSetup.Scope AG Set

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {s : Spire l} {Ω : Set (Offset S.n F)} {hΩ : Ω.Nonempty}
  (a : Airspace s) (P : Dome (l.imprint hΩ) a.fan) (n : ℕ)

def post (j : ℝ) (d : P.Fees) :=
  letI := (l.imprint hΩ).action
  (a.sticker P n j d).atD

open Classical in
/-- The pair reading; cf. `Eagle.coupon`. -/
def reading (k : Mask S) (j : ℝ) (f : s.Pair → ℝ) (x : s.Pair) : ℝ :=
  if a.holds n k x then
    j*((yaw n : ℝ)*a.depth n - (a.season n).shortfall (a.pair x)) + f x
  else 0

variable {a P n} {j : ℝ} {d : P.Fees} {f : s.Pair → ℝ} {k : Mask S}
  {x : s.Pair} {z : l.Imprint Ω}

lemma post_of_notMem (j d z) {y} (hy : y ∉ (a.season n).here) :
    a.post P n j d z y = 0 :=
  P.marker_away _ _ _ _ hy

lemma gateway_mark (L : z.left () = x.1.label) (R : z.right () = x.2.label)
    (hz : z.g () ∈ k) :
    s.Gateway k x.1 x.2 := by
  refine ⟨_,hz,?_⟩
  rw [← R,← L]
  rfl

lemma gateway_iff (L : z.left () = x.1.label) (R : z.right () = x.2.label)
    (hz : z.g () ∈ k) :
    a.holds n k x ↔ a.pair x ∈ (a.season n).here :=
  and_iff_right (gateway_mark L R hz)

namespace Card

variable (c : a.Card P n) (ink : a.Inks P n d f)
include c ink

lemma reading_mark (j) (L : z.left () = x.1.label) (R : z.right () = x.2.label)
    (hz : z.g () ∈ k) :
    a.post P n j d z (a.pair x) = a.reading n k j f x := by
  by_cases hy : a.pair x ∈ (a.season n).here
  · rw [reading, ite_eq_left ((gateway_iff L R hz).mpr hy)]
    exact c.quote_here j ink L R hy
  · rw [reading, ite_eq_right (mt (gateway_iff L R hz).mp hy)]
    exact post_of_notMem _ _ _ hy

variable {y : ℕ → S.QuakeShape} {I : Type*} {r : Station I l y} {A : Badges}

lemma posting (hk : ↑k ⊆ Ω) (h : Swivel r A a) (st : ∀ i, s.Stays (r.v i)) (j) :
    h.Posting k (a.post P n j d) (fun u => a.reading n k j f (h.pair (st u.1) u.2)) where
  mark i x z t := by
    obtain ⟨B,hB⟩ := c.stationary.level
    rw [← c.reading_mark ink j (t.left (st i)) (t.right (st i)) t.1]
    exact hB _ _ B le_rfl _ _ _ (h.near_back (st i) x B)
  hits i x hx := by
    apply h.gateway_ticket (st i) hk
    unfold reading at hx
    split at hx
    · next u => exact u.1
    · exact (lt_irrefl _ hx).elim

end Card

variable [Roofs]

variable (a P n) in
/-- Excellent joint roof in season. -/
structure Beacon : Prop extends a.Card P n where
  fires : ∃ T N, P.Excellent T N ∧ (a.season n).Active T N

variable (a P n j) in
structure Bright (d : P.Fees) : Prop extends a.Beacon P n where
  margin : P.Margin (a.season n) j (a.flag P n j d)

namespace Bright

variable (b : a.Bright P n j d)
include b

lemma pos : 0 < j := b.margin.pos

lemma sticker_range (z y) : a.sticker P n j d z y ∈ Icc 0 (j * a.depth n) := by
  obtain ⟨_,_,_,he⟩ := b.fires
  exact b.margin.bounds he z y

lemma post_range (z y) : a.post P n j d z y ∈ Icc 0 (j * a.depth n) :=
  b.sticker_range _ _

lemma capped : Capped (a.post P n j d) := ⟨_,fun _ _ => (b.post_range ..).2⟩

variable (ink : a.Inks P n d f) (hk : ↑k ⊆ Ω)
include ink hk

lemma reading_range (x) : a.reading n k j f x ∈ Icc 0 (j * a.depth n) := by
  by_cases h : a.holds n k x
  · obtain ⟨g,hg,R⟩ := h.1
    let z : l.Imprint Ω := ⟨fun _ => x.1.label, fun _ => g, hk hg⟩
    rw [← b.toCard.reading_mark ink j (z := z) rfl R.symm hg]
    exact b.post_range ..
  · rw [reading,ite_eq_right h]
    exact ⟨le_rfl,mul_nonneg b.pos.le (b.valid.depth_pos _).le⟩

variable {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}
  {r : Station I l y} {A : Badges} {E : Type*} [Lattice E] [Ranked E] [Lowers E] [OrderBot E]

lemma bid (h : Swivel r A a) (st : ∀ i, s.Stays (r.v i))
    {B : Surface (U.Sky (r.poses A)) E} (rich : B.Rich (r.Home U A)) :
    (h.roll Ω k).bid B (a.post P n j d) =
      B.env (r.Home U A) (voice fun u => a.reading n k j f (h.pair (st u.1) u.2)) := by
  refine (b.toCard.posting ink hk h st j).bid ?_ rich b.capped
  refine ⟨j * a.depth n,fun u => ?_⟩
  have v := b.reading_range ink hk (h.pair (st u.1) u.2)
  exact (abs_of_nonneg v.1).le.trans v.2

end Bright

lemma Beacon.bright (h : a.Beacon P n) {b : ℝ} (ink : a.Inks P n d f)
    (bd : ∀ x, |f x| ≤ b) (l : a.Light n j b) : a.Bright P n j d :=
  ⟨h,h.toCard.margin ink (fun x _ => bd x) l⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Airspace
