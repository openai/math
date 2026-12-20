module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Crystal.Ascent
public import OAI.NumberTheory.EllipticRank.Oscillator.Relay

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive) [z.Ukulele]

open Arena Tunnel
variable [PlaceAPI] [Rails]
variable {s : Slot} {l : Low s}

open Crystal.Deck Hearth Dynamo Harp
variable [z.Printer]

variable {a : Duet} {p : Permit}
omit [PlaceAPI] [Rails] [z.Printer] in
lemma FreshPair.away (h : FreshPair p a) {k} (m : k ∈ p.rows) : Away a k :=
  fun i e => h i (e.symm ▸ m)

variable {z}
variable {g : (z.Pool s).Aut} {σ : z.k.Iris → HPerm (Actor z.E)}

omit [z.Ukulele] [Rails] [z.Printer] in
/-- Local parallel stickers commute with sparse notes. -/
lemma Sticker.remote (h : z.Sticker g σ) {r}
    (e : ∀ i : z.k.Iris, z.Stop s i.p → Parallel r (σ i)) :
    z.Remote g r := by
  intro j hj
  have b := z.badge_poolAct h.1 (varnish_noteLine j)
  exact (h.badge.mul b).eq (b.mul h.badge) fun i hp => hj.parallel (e i hp)

variable [z.Weld] [z.Airtime]
variable {I J : NSA.Obj.{0}}
variable {X : Packet z.E ⟶ᵢ I} {Y : Packet z.E ⟶ᵢ J}

lemma Sticker.ray (h : z.Sticker g σ)
    (e : ∀ i : z.k.Iris, z.Stop s i.p → Swaps (σ i) X Y)
    (x : ThinArrow X := by brief) (y : ThinArrow Y := by brief) :
    g (z.onto l (z.ray X)) = z.onto l (z.ray Y) :=
  h.filmRay e x y (z.exposed_ray l _) (z.exposed_ray l _)

lemma Sticker.back (h : z.Sticker g σ)
    (e : ∀ i : z.k.Iris, z.Stop s i.p → Swaps (σ i) X Y)
    (x : ThinArrow X := by brief) (y : ThinArrow Y := by brief) :
    g (z.onto l (z.back X)) = z.onto l (z.back Y) :=
  h.filmBack e x y (z.exposed_back l _) (z.exposed_back l _)

lemma Sticker.seed (h : z.Sticker g σ)
    (e : ∀ i : z.k.Iris, z.Stop s i.p → Keeps (σ i)) :
    g (z.onto l z.seed) = z.onto l z.seed := by
  rw [z.seed_eq, (z.exposed_mt l).onto_add (z.exposed_ray l _),Arena.Obj.Iso.map_add,
    h.filmMT (fun i hp => (e i hp).1) (z.exposed_mt l),
    h.ray (fun i hp => (e i hp).2)]

variable {start : z.Z.Pt}

lemma Node.sticker (node : z.Node p start) (h : z.Sticker g σ)
    (e : ∀ i : z.k.Iris, z.Stop s i.p → Keeps (σ i))
    (m : ∀ r ∈ p.rows, ∀ i : z.k.Iris, z.Stop s i.p → Parallel r (σ i)) :
    g (z.onto l start) = z.onto l start :=
  node.far_fixed l g (fun r hr => h.remote (m r hr)) (h.seed e)

variable (l) {r : Row}

lemma Node.thrust (node : z.Node p start) (fresh : FreshPair p a) (b θ) :
    z.thrust s a b θ (z.onto l start) = z.onto l start :=
  node.sticker (z.sticker_thrust l ..) (fun _ _ => spiral_keeps ..)
    (fun _ hr _ _ => spiral_parallel (fresh.away hr) _)

end OAI.NumberTheory.RankCircuits.Archive
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA Igneous
variable {E : EC.Env} {a : Duet} {r : Row}

lemma chase_parallel (e : duetRow a 0 ≠ r) (i : Iris E) : Parallel r (chase a i) :=
  steer_parallel E fun _ g => (spin_plain_flat _ _ _ (fun _ => g _ (by simpa using e))).eq

lemma incline_parallel (e : duetRow a 0 ≠ r) (g : ToneEnd E) :
    Parallel r (spiral a (inclineBy g)) := by
  refine steer_parallel E fun ρ thin => ?_
  have : twirl a (inclineBy g) ρ = ρ := by
    apply arr_ext
    intro x
    rw [←ipair_eta x]
    generalize ifst x = k
    by_cases h : Away a k
    · exact twirl_out _ _ _ k h _

    unfold Away at h
    push Not at h
    obtain ⟨i,rfl⟩ := h
    rw [twirl_at]
    rcases legs_cases i with rfl|rfl
    · rw [incline_h,block_apply]
    · rw [incline_v,block_apply,block_apply,thin (ipair (duetRow a 0) _) (by simpa using e)]
      rw [show g 0 = 0 by standardize; exact map_zero g]
      standardize; exact sub_zero _
  rw [spin_shift,this]

end OAI.NumberTheory.RankCircuits.Crystal.Deck

namespace OAI.NumberTheory.RankCircuits.Archive
open NSA Igneous Square Crystal.Deck
set_option synthInstance.maxSize 4096

variable (z : Archive)
variable [PlaceAPI]
variable {s : Slot} (l : Low s)
variable {a : Duet} {r : Row}
include l

lemma remote_fChase (e : duetRow a 0 ≠ r) :
    z.Remote (z.fChase s a) r :=
  (z.sticker_fChase l _).remote fun _ _ => chase_parallel e _

lemma remote_lunge (e : duetRow a 0 ≠ r) (k) :
    z.Remote (z.lunge s a k) r :=
  (z.sticker_lunge l ..).remote fun _ _ => incline_parallel e _

lemma remote_poolSlam (e : duetRow a 0 ≠ r) (k) :
    z.Remote (z.poolSlam s a k) r :=
  (z.sticker_poolSlam l ..).remote fun _ _ => incline_parallel e _

open Tunnel Hearth
variable [z.Ukulele] [Rails] [z.Printer] [z.Airtime] [z.Weld]
variable {z} {p : Permit} {X : z.Z.Pt}

lemma Node.fChase (n : z.Node p X) (h : duetRow a 0 ∉ p.rows) :
    z.fChase s a (z.onto l X) = z.onto l X :=
  n.sticker (z.sticker_fChase l _) (fun _ _ => spiral_keeps ..)
    (fun _ hr _ _ => chase_parallel (fun e => h (e.symm ▸ hr)) _)

end OAI.NumberTheory.RankCircuits.Archive
