module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Audio
public import OAI.NumberTheory.Langlands.LatticeModifications.Drum.DrumWest

/-!
# Splitting off some badges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

lemma Role.valid_slice (X : Role U r) (P : ℕ → Prop) [DecidablePred P] :
    r.Valid U (X.A.filter fun b => P b.slot) := by
  refine X.valid.region (Finset.filter_subset _ _) ?_
  intro k hk
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
  ext a
  rw [Badges.mem_atSlot, Badges.mem_atSlot, Finset.mem_filter]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨ha, e⟩
    exact ⟨⟨ha, by rw [e]; exact (Finset.mem_filter.mp hb).2⟩, e⟩

/-- Both subwords must be valid: fastest cube speed separation
isn't inherited on *arbitrary* subwords dropping the fastest. -/
structure Cleave (X : Role U r) where
  west : Badges
  east : Badges
  cat : CatWords west east X.A
  first : X.t ≠ [] → X.d.slot ∈ west.slots
  validWest : r.Valid U west
  validEast : r.Valid U east

namespace Cleave

open CategoryTheory.Langlands

variable {X : Role U r} (s : Cleave X)

def left : Role U r :=
  ⟨s.west, s.validWest, X.d, Drum.west s.west X.t s.first⟩

def right : Role U r :=
  .plain s.validEast

lemma right_active : s.right.active := Role.plain_active _

lemma left_active (hx : X.active)
    (hw : X.t ≠ [] → r.Fast U s.left.A X.d.slot X.d.fast) :
    s.left.active := by
  intro ht
  have hn : X.t ≠ [] := by
    intro h
    apply ht
    rw [← List.length_eq_zero_iff]
    exact (Drum.west_length ..).trans (List.length_eq_zero_iff.mpr h)
  exact ⟨hw hn, (hx hn).compact, (hx hn).strict, (hx hn).spread⟩

lemma left_active_disjoint (hx : X.active) (hd : Disjoint s.west.slots s.east.slots) :
    s.left.active := by
  refine s.left_active hx (fun hn => ?_)
  have f := (hx hn).fast
  unfold Station.Fast at f
  rw [s.cat.slotLeft hd (s.first hn)] at f
  exact f

lemma left_slots : s.left.A.slots ⊆ X.A.slots :=
  Finset.image_subset_image s.cat.left

lemma right_slots : s.right.A.slots ⊆ X.A.slots :=
  Finset.image_subset_image s.cat.right

lemma factor (t : Tint) :
    X.factor t = s.left.factor t * s.right.factor t := by
  rw [Role.factor, ← s.cat.eq, Finset.sum_union s.cat.disj, neg_add, Real.exp_add]
  rfl

lemma rate (hd : Disjoint s.west.slots s.east.slots) :
    X.rate = s.left.rate * s.right.rate :=
  s.cat.slot_sigma _ hd

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} (b : Audio f C P v)

open scoped Ac

def solder (i) : IsoA ((s.left.aerial b).bundle i ⊗ₒ (s.right.aerial b).bundle i)
    ((X.aerial b).bundle i) :=
  Drum.mergeWest r (b.q i) P s.cat X.t s.first i

lemma merge (t : Tint) {i} {x : s.left.sites i} {y : s.right.sites i} {z : X.sites i}
    (hx : z.Projects x) (hy : z.Projects y) :
    ((gen (C i)).iso (s.solder b i)).sub
      (((s.left.play b t).cut i x).tensor ((s.right.play b t).cut i y)) =
      (X.play b t).cut i z :=
  Drum.cut_mergeWest (r.tip (-t)) (b.q i) P s.cat X.t s.first hx hy

lemma mass (t : Tint) (i) :
    (X.play b t).mass i = (s.left.play b t).mass i * (s.right.play b t).mass i :=
  Drum.mass_west (r.tip (-t)) b.q _ P s.cat X.t s.first i

def pairing (hd : Disjoint s.west.slots s.east.slots) :
    Aerial.Pairing (s.left.aerial b) (s.right.aerial b) (X.aerial b) :=
  ⟨s.solder b, Drum.unit_west r b.q _ P s.cat X.t s.first hd⟩

lemma rectangle {S : Set (Σ i, s.left.sites i)} {T : Set (Σ i, s.right.sites i)}
    {R : Set (Σ i, X.sites i)} (hd : Disjoint s.west.slots s.east.slots)
    (h : ∀ i (x : s.left.sites i) (y : s.right.sites i) (z : X.sites i),
      z.Projects x → z.Projects y → (⟨i, z⟩ ∈ R ↔ ⟨i, x⟩ ∈ S ∧ ⟨i, y⟩ ∈ T))
    (t : Tint) :
    Capsule.Rectangle (s.left.play b t) (s.right.play b t) (X.play b t) U
      (s.pairing b hd) S T R where
  mass := .of_forall (s.mass b t)
  split := .of_forall fun i z hz => by
    have hx := z.projects_restrict (A := s.left.A) s.left_slots
    have hy := z.projects_restrict (A := s.right.A) s.right_slots
    obtain ⟨hs, ht⟩ := (h _ _ _ _ hx hy).mp hz
    exact ⟨_, _, hs, ht, s.merge b t hx hy⟩
  pair := .of_forall fun i x y hx hy => by
    have hs := Venue.Pose.zip_left s.cat x y
    have ht := Venue.Pose.zip_right s.cat x y hd
    exact ⟨_, (h i _ _ _ hs ht).mpr ⟨hx, hy⟩, s.merge b t hs ht⟩

end Cleave

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
