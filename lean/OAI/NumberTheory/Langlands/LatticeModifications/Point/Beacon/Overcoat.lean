module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lining
public import OAI.NumberTheory.Langlands.LatticeModifications.Arcade
public import OAI.NumberTheory.Langlands.LatticeModifications.Plumage
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.KitSplit
import OAI.NumberTheory.Langlands.LatticeModifications.PoseMerge
public import OAI.NumberTheory.Langlands.LatticeModifications.Cased
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth

/-!
# Passive overcoat of point jobs

Stripped of site geometry. Enlargement leaves forecast unchanged;
every large-word lot factors, and conversely any lot can be enlarged
on a controlled list filling a prescribed amount `e` in passive
rank (all widths). Units compare by exactly `e`.

Produced from actual passive fills.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter
open scoped Ac

variable [GenericKit.{0}]

namespace Point.Beacon

open PointJob Terrain

section
variable [VelocityKit.{0}] {B : Backdrop} {I : Type} (o : Beacon B I)
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope o.p} {y : ℕ → S.QuakeShape} {j : ℕ}
  {U : UFrame I}
  (r : Station I l y)
  {A G W : Badges}

local notation "cap[" a "]" => capX o r a
local notation "job[" a "," f "]" => Lease.job (leaseX o r a f)

def seamX (h : CatWords A G W) (i) :
    IsoA (cap[A].bundle i ⊗ₒ cap[G].bundle i) (cap[W].bundle i) :=
  r.bundleMerge (o.out i).flautist ⊤ h i

private lemma mass_scale (h : CatWords A G W) (i) (zero : (r.s i).score = 0) :
    cap[W].mass i = cap[A].mass i * cap[G].mass i := by
  simp_rw [o.mass_eq r i zero]
  rw [← h.eq]
  exact Finset.prod_union h.disj

private lemma unit_one (s : A.slots = {j}) (i) {a : Badge} (ha : a ∈ A)
    (fast : ∀ b ∈ A, b ≠ a →
      (r.x b).speed (r.micro i b) < (r.x a).speed (r.micro i a)) :
    cap[A].unit i =
      B.gears.boost S.clock.totalDim ((r.s i).ratio a) (r.x a) (r.micro i a) *
        B.surchargeX r.x A (r.micro i) := by
  have e : A.atSlot j = A := by
    ext b
    simp only [Badges.mem_atSlot,and_iff_left_iff_imp]
    intro hb
    simpa only [s,Finset.mem_singleton] using
      (show b.slot ∈ A.slots from Finset.mem_image_of_mem _ hb)
  change (⊤ : Reserve).unit .. = _
  rw [Reserve.top_unit, Badges.unit, s, Finset.prod_singleton, e]
  exact Gears.unit_eq _ _ _ _ _ ha fast

private lemma lot_seamX (h : CatWords A G W) (i)
    {P : r.poses A i} {Q : r.poses G i} {R : r.poses W i}
    (ha : R.Projects P) (hg : R.Projects Q) :
    stitched (seamX o r h i) (cap[A].cut i P) (cap[G].cut i Q) =
      cap[W].cut i R :=
  r.cut_merge ⊤ (o.out i).flautist h ha hg

lemma overcoatX (h : CatWords A G W) (v : r.Valid U W)
    (s : A.slots = {j}) (sw : W.slots = {j})
    {a} (ha : a ∈ A)
    (fast : FastestChip U W r.x (fun b i => r.micro i b) a)
    (f : Fleck r.v j) (cf : f.Cased U)
    (zero0 : r.s0.score = 0) (zero : ∀ i, (r.s i).score = 0)
    (feather : o.Plumage r U G) (va : cap[A].Valid U)
    (vg : ∃ k, ∀ᶠ i in U.f, ∀ x, rk (cap[G].cut i x) ≤ k * cap[G].mass i) :
    job[A,f].Overcoat job[W,f] U (seamX o r h)
      (fun i => B.surchargeX r.x G (r.micro i)) where
  positive := (leaseX ..).positive _
  positive' := (leaseX ..).positive _
  extra i := B.surchargeX_pos ..
  forecast := by
    funext x
    change _ * _ = _ * _
    congr 1
    simp only [Schedule.sigma, Schedule.vol, s, sw, Schedule.weight, zero0,
      Pi.zero_apply, Finset.sum_const_zero]
  units := by
    have fe : ∀ᶠ i in U.f, ∀ b ∈ W, b ≠ a →
        (r.x b).speed (r.micro i b) < (r.x a).speed (r.micro i a) := by
      exact (eventually_all_finite W.finite_toSet).mpr fun b hb =>
        eventually_all.mpr fun ne => (fast.2 b hb ne).eventually_speed_lt
          (v.flight.big a fast.1) (v.flight.big b hb)
    filter_upwards [fe] with i hi
    change cap[W].unit i = cap[A].unit i * _
    rw [unit_one o r sw i fast.1 hi, unit_one o r s i ha (fun b hb => hi b (h.left hb)),
      mul_assoc, ← h.eq]
    exact congrArg (_ * ·) (Finset.prod_union h.disj)
  coat := by
    obtain ⟨k,hk⟩ := va.cut_le
    obtain ⟨m,hm⟩ := vg
    let K := max 1 (max k m)
    have kl : k ≤ K := le_max_of_le_right (le_max_left ..)
    have ml : m ≤ K := le_max_of_le_right (le_max_right ..)
    refine ⟨K,lt_max_of_lt_left one_pos,?_⟩
    filter_upwards [hk,hm] with i hx hy D _
    constructor
    · rintro _ ⟨P,-,rfl⟩
      exact (hx P).trans (mul_le_mul_of_nonneg_right kl (cap[A].mass_pos i).le)
    · rintro _ ⟨R,⟨zone,inside⟩,rfl⟩
      let sub := Finset.image_subset_image (f := Badge.slot) h.left
      have ha' := R.projects_restrict sub
      have hg := R.projects_restrict (Finset.image_subset_image h.right)
      have jA : j ∈ A.slots := by simp [s]
      refine ⟨_, ⟨_,⟨(f.restrict_iff sub jA).mpr zone, ha'.inside inside h.left⟩, rfl⟩, _,
        lot_seamX o r h i ha' hg, ?_⟩
      rw [show job[W,f].mass i = _ from mass_scale o r h i (zero i), mul_left_comm K]
      exact mul_le_mul_of_nonneg_left
        ((hy _).trans (mul_le_mul_of_nonneg_right ml (cap[G].mass_pos i).le))
        (cap[A].mass_pos i).le
  fill {δ} hd hd' := by
    classical
    obtain ⟨n,hn⟩ := r.allows_spot cf s
    obtain ⟨K,hK,fill⟩ := feather n hd hd'
    refine ⟨K,hK,?_⟩
    filter_upwards [hn,fill] with i hn hf D hD
    rintro _ ⟨P,hp,rfl⟩
    have hp' := hn D hD P hp
    have sub : G.slots ⊆ A.slots := by
      rw [s,← sw]
      exact Finset.image_subset_image h.right
    obtain ⟨g,yes,cost,full⟩ := hf (P.restrict sub) ((P.projects_restrict sub).tier hp'.1)
    refine ⟨g.image (cap[G].cut i), ?_, ?_, fun H hH => ?_⟩
    · intro y hy
      obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨pair,allow⟩ := yes Q hQ
      have ha' := Venue.Pose.zip_left h P Q
      have hg := Venue.Pose.zip_right_of_pair h P Q
        (fun k _ hb => (congrFun pair ⟨_,hb⟩).symm)
      refine ⟨_, ⟨?_,((h.allows ha' hg n).mpr ⟨hp', allow⟩).2⟩,
        (lot_seamX o r h i ha' hg).symm⟩
      obtain ⟨jm,near⟩ := hp.1
      exact ⟨ha'.slots jm, (ha'.pair ⟨_,jm⟩).symm ▸ near⟩
    · change _ * cap[W].mass i ≤ K * cap[A].mass i * _
      rw [mass_scale o r h i (zero i), mul_left_comm, mul_comm K, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le)
          (cap[G].mass_pos i).le).trans cost) (cap[A].mass_pos i).le
    · rw [bid, Finset.sup_image]
      exact full H hH

end

variable [VelocityKit.{0}] {B : Backdrop} {I : Type} (o : Beacon B I)
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope o.p} {y : ℕ → S.QuakeShape} {j : ℕ}
  {U : UFrame I}
  (T : I → Terrain l y) (t : Terrain l y) (z : I → Badge → ℕ)
  {A G W : Badges}

local notation "cap[" a "]" => cap o T t z a
local notation "r" => land T t z
local notation "job[" a "," f "]" => Lease.job (lease o T t z a f)

def seam (h : CatWords A G W) (i) :
    IsoA (cap[A].bundle i ⊗ₒ cap[G].bundle i) (cap[W].bundle i) :=
  (r).bundleMerge (o.out i).flautist ⊤ h i

lemma overcoat (h : CatWords A G W) (v : (r).Valid U W)
    (s : A.slots = {j}) (sw : W.slots = {j})
    {a} (ha : a ∈ A)
    (fast : FastestChip U W Badge.chip (fun b i => (r).micro i b) a)
    (f : Fleck (r).v j) (cf : f.Cased U)
    (feather : o.Feathers l) (va : cap[A].Valid U) (vg : cap[G].Valid U) :
    job[A,f].Overcoat job[W,f] U (seam o T t z h) (fun i => B.surcharge G (z i)) :=
  overcoatX o (land T t z) h v s sw ha fast f cf rfl (fun _ => rfl)
    (feather (v.mono h.right)) va vg.cut_le

end Point.Beacon
end OAI.NumberTheory.Langlands.LatticeModifications
