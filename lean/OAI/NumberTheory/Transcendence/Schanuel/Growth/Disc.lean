module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Lattice
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk
public import OAI.Analysis.Harmonic.Subharmonic

/-!
# Discs of limit states

A disc is represented by a family of holomorphic discs in finite state spaces.
Subharmonic scalar profiles yield a maximum principle and uniqueness of the
extension from the boundary circle.
-/

public section
noncomputable section

open OAI.Analysis

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Metric Filter CAT
open scoped Alphabet

variable {ι : Type*}

@[expose] section

/-- Closed unit disk. -/
abbrev ClosedUnitDisc : Type := ↥(closedBall (0 : ℂ) 1)

/-- Boundary inclusion. -/
def rim (z : ι → Circle) : ι → ClosedUnitDisc :=
  fun i => ⟨z i, sphere_subset_closedBall (z i).property⟩

@[simp] theorem rim_val (z : ι → Circle) (i : ι) :
    (rim z i : ℂ) = z i := rfl

variable {B : ScaledFamily ι} [StateSpace.Facts] {X Y : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]

/-- A macroscopic object family is a disk if it can be witnessed by one family of
actual W-holomorphic disks jointly representing it and respecting caps [0,1].
Parameters may vary with the ultrafilter index throughout. -/
def Disc (x : (ι → ClosedUnitDisc) → LimitState B X) : Prop :=
  ∃ p : ∀ i, ℂ → B.arena i (X i),
    (∀ i, WHolo (p i) (closedBall 0 1)) ∧
    (∀ i z, z ∈ closedBall 0 1 → StateSpace.Caps 0 1 (p i z)) ∧
    ∀ z : ι → ClosedUnitDisc, StateFamily.Represents (fun i => p i (z i)) (x z)

/-- A family of limit states has representatives varying
continuously for each index, respecting caps [0,1]. -/
def HasContinuousRep {K : Type*} [TopologicalSpace K] (x : (ι → K) → LimitState B X) : Prop :=
  ∃ p : ∀ i, K → B.arena i (X i),
    (∀ i, Continuous (p i)) ∧
    (∀ i z, StateSpace.Caps 0 1 (p i z)) ∧
    ∀ z : ι → K, StateFamily.Represents (fun i => p i (z i)) (x z)

/-- Scalar test represented by subharmonic functions modulo infinitesimals. -/
def SubharmonicProfile {U : Ultrafilter ι} (v : (ι → ClosedUnitDisc) → RealGerm U) : Prop :=
  ∃ p : ι → ℂ → ℝ,
    (∀ i, Subharmonic (p i) (closedBall 0 1)) ∧
    ∀ z, trim U (fun i => p i (z i)) = v z

end

variable {U : Ultrafilter ι} {v w : (ι → ClosedUnitDisc) → RealGerm U}

theorem SubharmonicProfile.congr (h : SubharmonicProfile v) (he : ∀ z, v z = w z) : SubharmonicProfile w :=
  (funext he : v = w) ▸ h

theorem SubharmonicProfile.const (a : ι → ℝ) : SubharmonicProfile (fun _ => trim U a) :=
  ⟨fun i _ => a i, fun _ => Subharmonic.const _, fun _ => rfl⟩

theorem SubharmonicProfile.add (h : SubharmonicProfile v) (k : SubharmonicProfile w) : SubharmonicProfile (fun z => v z + w z) := by
  obtain ⟨p, hp, hpv⟩ := h
  obtain ⟨q, hq, hqw⟩ := k
  exact ⟨_, fun i => (hp i).add (hq i), fun z => by rw [trim_add, hpv, hqw]⟩

/-- A subharmonic profile attains its maximum on the boundary circle. -/
theorem SubharmonicProfile.maximum (h : SubharmonicProfile v) : ∃ ζ, ∀ z, v z ≤ v (rim ζ) := by
  obtain ⟨p, hp, hpv⟩ := h
  have hi (i) : ∃ ζ : Circle, ∀ z ∈ closedBall 0 1, p i z ≤ p i ζ := by
    obtain ⟨ζ, hζ, hζm⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMaxOn
      ⟨1, by simp⟩ ((hp i).continuousOn.mono sphere_subset_closedBall)
    exact ⟨⟨ζ, hζ⟩, (hp i).le_const_closedBall one_pos (fun _ hz => hζm hz)⟩
  choose ζ hζ using hi
  refine ⟨ζ, fun z => ?_⟩
  rw [← hpv, ← hpv]
  exact trim_mono (.of_forall fun i => hζ i _ (z i).property)

theorem SubharmonicProfile.le_of_rim (h : SubharmonicProfile v) {a : RealGerm U} (hr : ∀ z, v (rim z) ≤ a)
    (z) : v z ≤ a :=
  let ⟨ζ, hζ⟩ := h.maximum
  (hζ z).trans (hr ζ)

/-- A pair of sub/superharmonic profiles. -/
structure HarmonicProfile (v : (ι → ClosedUnitDisc) → RealGerm U) : Prop where
  pos : SubharmonicProfile v
  neg : SubharmonicProfile (fun z => - v z)

theorem HarmonicProfile.le_of_rim (h : HarmonicProfile v) (k : HarmonicProfile w)
    (hr : ∀ z, v (rim z) ≤ w (rim z)) (z) : v z ≤ w z := by
  rw [← sub_nonpos, sub_eq_add_neg]
  exact (h.pos.add k.neg).le_of_rim (fun ζ => by rw [← sub_eq_add_neg]; exact sub_nonpos.mpr (hr ζ)) z

theorem HarmonicProfile.eq_of_rim (h : HarmonicProfile v) (k : HarmonicProfile w)
    (hr : ∀ z, v (rim z) = w (rim z)) (z) : v z = w z :=
  (h.le_of_rim k (fun ζ => (hr ζ).le) z).antisymm
    (k.le_of_rim h (fun ζ => (hr ζ).ge) z)

theorem HarmonicProfile.const_of_rim (h : HarmonicProfile v) {a : RealGerm U}
    (hr : ∀ z, v (rim z) = a) (z) : v z = a :=
  (h.pos.le_of_rim (fun ζ => (hr ζ).le) z).antisymm
    (neg_le_neg_iff.mp (h.neg.le_of_rim (fun ζ => neg_le_neg (hr ζ).ge) z))

theorem HarmonicProfile.congr (h : HarmonicProfile v) (he : ∀ z, v z = w z) : HarmonicProfile w :=
  (funext he : v = w) ▸ h

theorem HarmonicProfile.sub (h : HarmonicProfile v) (k : HarmonicProfile w) :
    HarmonicProfile (fun z => v z - w z) :=
  ⟨(h.pos.add k.neg).congr (fun _ => (sub_eq_add_neg ..).symm),
   (k.pos.add h.neg).congr (fun _ => by rw [neg_sub, sub_eq_add_neg])⟩

theorem _root_.OAI.Analysis.Scale.subharmonicProfile_eval (s : Scale ι) {p : ι → ℂ → ℝ}
    (hp : ∀ i, Subharmonic (p i) (closedBall 0 1)) :
    SubharmonicProfile (fun z => s.eval fun i => p i (z i)) :=
  ⟨_, fun i => (hp i).nonneg_mul (s.nonneg i), fun _ => rfl⟩

variable {B : ScaledFamily ι} [StateSpace.Facts] {X Y : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]

variable {K L : Type*} [TopologicalSpace K] [TopologicalSpace L]

/-- Strengthened version of Band.exists_rep with everywhere caps. -/
theorem LimitState.Band.exists_everywhere {l u : ℝ} {a : LimitState B X} (h : LimitState.Band l u a) :
    ∃ x : StateFamily B X, x.Represents a ∧ ∀ i, StateSpace.Caps l u (x i) := by
  classical
  obtain ⟨x, hx, hc⟩ := h.exists_rep
  exact ⟨fun i => if StateSpace.Caps l u (x i) then x i else (B.arena i).anchor (X i) l,
    hx.congr_eventually (hc.mono (fun _ hi => (ite_eq_left hi).symm)),
    fun i => by dsimp only; split; assumption; exact StateSpace.caps_anchor _ le_rfl h.ordered⟩

namespace HasContinuousRep

variable {x x' : (ι → K) → LimitState B X} {y : (ι → K) → LimitState B Y}

theorem congr (h : HasContinuousRep x) (e : ∀ z, x z = x' z) : HasContinuousRep x' :=
  (funext e : x = x') ▸ h

theorem band (h : HasContinuousRep x) (z) : LimitState.Band 0 1 (x z) :=
  let ⟨_, _, hc, hs⟩ := h
  (hs z).band (.of_forall fun i => hc i (z i))

theorem eq_of_eventually (h : HasContinuousRep x) {z z'} (he : ∀ᶠ i in B.U, z i = z' i) : x z = x z' :=
  let ⟨p, _, _, hs⟩ := h
  ((hs z).congr_eventually (he.mono fun i => congrArg (p i))).unique (hs z') rfl

theorem const {a : LimitState B X} (h : LimitState.Band 0 1 a) : HasContinuousRep (fun _ : ι → K => a) :=
  let ⟨p, hs, hc⟩ := h.exists_everywhere
  ⟨fun i _ => p i, fun _ => continuous_const, fun i _ => hc i, fun _ => hs⟩

theorem comp (h : HasContinuousRep x) {φ : ι → L → K} (hφ : ∀ i, Continuous (φ i)) :
    HasContinuousRep (fun z => x (fun i => φ i (z i))) :=
  let ⟨_, hp, hc, hs⟩ := h
  ⟨_, fun i => (hp i).comp (hφ i), fun i _ => hc i _, fun _ => hs _⟩

theorem pack (h : HasContinuousRep x) (k : HasContinuousRep y) :
    HasContinuousRep (fun z => (x z).pack (y z)) :=
  let ⟨p, hp, hc, hs⟩ := h
  let ⟨q, kq, kc, ks⟩ := k
  ⟨fun i z => Circuit.pack (p i z) (q i z),
   fun i => Circuit.continuous_pack.comp ((hp i).prodMk (kq i)),
   fun i z => (hc i z).pack (kc i z), fun z => (hs z).pack (ks z)⟩

theorem on_rim {x : (ι → ClosedUnitDisc) → LimitState B X} (h : HasContinuousRep x) :
    HasContinuousRep (fun z => x (Growth.rim z)) :=
  h.comp (φ := fun _ (z : Circle) =>
    ⟨z, sphere_subset_closedBall z.property⟩)
    (fun _ => continuous_subtype_val.subtype_mk _)

end HasContinuousRep

variable {x x' : (ι → ClosedUnitDisc) → LimitState B X} {y : (ι → ClosedUnitDisc) → LimitState B Y}

namespace Disc

theorem congr (h : Disc x) (e : ∀ z, x z = x' z) : Disc x' :=
  (funext e : x = x') ▸ h

theorem hasContinuousRep (h : Disc x) : HasContinuousRep x :=
  let ⟨p, hp, hc, hs⟩ := h
  ⟨fun i z => p i z,
   fun i => continuousOn_iff_continuous_domRestrict.mp (hp i).continuousOn,
   fun i z => hc i z z.property, hs⟩

theorem band (h : Disc x) (z) : LimitState.Band 0 1 (x z) := h.hasContinuousRep.band z

theorem const {a : LimitState B X} (h : LimitState.Band 0 1 a) : Disc (fun _ => a) :=
  let ⟨p, hs, hc⟩ := h.exists_everywhere
  ⟨fun i _ => p i, fun _ => WHolo.const .., fun i _ _ => hc i, fun _ => hs⟩

theorem comp (h : Disc x) {φ : ι → ℂ → ℂ}
    (hc : ∀ i, ContinuousOn (φ i) (closedBall 0 1))
    (hd : ∀ i, DifferentiableOn ℂ (φ i) (ball 0 1))
    (hm : ∀ i, Set.MapsTo (φ i) (closedBall 0 1) (closedBall 0 1)) :
    Disc (fun z => x (fun i => ⟨φ i (z i), hm i (z i).property⟩)) :=
  let ⟨_, hp, ha, hs⟩ := h
  ⟨_, fun i => (hp i).comp (hc i) (by
     rw [interior_closedBall _ one_ne_zero]
     exact hd i) (hm i),
   fun i _ hz => ha i _ (hm i hz), fun z => hs (fun i => ⟨φ i (z i), hm i (z i).property⟩)⟩

theorem pack (h : Disc x) (k : Disc y) :
    Disc (fun z => (x z).pack (y z)) :=
  let ⟨_, hp, hc, hs⟩ := h
  let ⟨_, kq, kc, ks⟩ := k
  ⟨_, fun i => (hp i).map₂ (kq i) Circuit.PreservesInterpolation.wMap_pack,
   fun i z hz => (hc i z hz).pack (kc i z hz), fun z => (hs z).pack (ks z)⟩

end Disc

omit [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] in
theorem StateFamily.subharmonicProfile_defect
    {p : ∀ i, ℂ → B.arena i (X i)}
    {q : ∀ i, ℂ → B.arena i (Y i)}
    (hp : ∀ i, WHolo (p i) (closedBall 0 1))
    (hq : ∀ i, WHolo (q i) (closedBall 0 1))
    (f : ∀ i, X i → Y i) :
    SubharmonicProfile (fun z => StateFamily.defect f (fun i => p i (z i)) (fun i => q i (z i))) :=
  B.subharmonicProfile_eval (fun i => (hp i).psh₂ (P := StateSpace.defect (f i)) (hq i)
    (StateSpace.continuous_defect (f i)) (StateSpace.defect_wCenter (f i)))

namespace Disc

theorem subharmonicProfile_defect (h : Disc x) (k : Disc y)
    {f : ∀ i, X i → Y i} (hf : B.QuasiAdditive f) :
    SubharmonicProfile (fun z => LimitState.defect f (x z) (y z)) :=
  let ⟨_, hp, _, hs⟩ := h
  let ⟨_, kq, _, ks⟩ := k
  (StateFamily.subharmonicProfile_defect hp kq f).congr (fun z => (hs z).defect_eq (ks z) hf)

theorem subharmonicProfile_D (h : Disc x) (k : Disc x') :
    SubharmonicProfile (fun z => LimitState.D (x z) (x' z)) :=
  k.subharmonicProfile_defect h .id

theorem map_of_rim (h : Disc x) (k : Disc y)
    {f : ∀ i, X i → Y i}
    (hr : ∀ ζ, LimitState.Map f (x (rim ζ)) (y (rim ζ))) (z) :
    LimitState.Map f (x z) (y z) :=
  let hf := (hr 1).quasi
  ⟨hf, le_antisymm ((h.subharmonicProfile_defect k hf).le_of_rim
    (fun ζ => (hr ζ).vanishes.le) z) (LimitState.defect_nonneg ..)⟩

theorem le_of_rim (h : Disc x) (k : Disc x')
    (hr : ∀ ζ, x (rim ζ) ≤ x' (rim ζ)) (z) :
    x z ≤ x' z :=
  LimitState.map_id_iff.mp (k.map_of_rim h (fun ζ => LimitState.map_id_iff.mpr (hr ζ)) z)

theorem eq_of_rim (h : Disc x) (k : Disc x')
    (hr : ∀ ζ, x (rim ζ) = x' (rim ζ)) (z) :
    x z = x' z :=
  (h.le_of_rim k (fun ζ => (hr ζ).le) z).antisymm
    (k.le_of_rim h (fun ζ => (hr ζ).ge) z)

/-- Disc length and its negative are subharmonic profiles. This also follows from
length being harmonic on the representing disks. -/
theorem levelShade_length (h : Disc x) : HarmonicProfile (fun z => (x z).length) := by
  constructor
  · refine (h.subharmonicProfile_D (.const (LimitState.band_anchor B X le_rfl zero_le_one))).congr ?_
    intro z
    rw [LimitState.D_of_le (h.band z).lower]
    simp
  · have hs : SubharmonicProfile (fun _ => -(LimitState.anchor B X 1).length) := by
      unfold LimitState.length StateFamily.length Scale.eval
      rw [← trim_neg]
      exact SubharmonicProfile.const _
    refine (((const (LimitState.band_anchor B X zero_le_one le_rfl)).subharmonicProfile_D h).add hs).congr ?_
    intro z
    rw [LimitState.D_of_le (h.band z).upper]
    abel

theorem length_of_rim (h : Disc x) {a : RealGerm B.U}
    (hr : ∀ ζ, (x (rim ζ)).length = a) (z) :
    (x z).length = a :=
  h.levelShade_length.const_of_rim hr z

end Disc

variable {loop : (ι → Circle) → LimitState B X}

omit [∀ i, Alphabet (X i)] in
theorem StateFamily.live_of_rim
    {p : ∀ i, ℂ → B.arena i (X i)}
    (hp : ∀ i, WHolo (p i) (closedBall 0 1))
    (hc : ∀ i z, z ∈ closedBall 0 1 → StateSpace.Caps 0 1 (p i z))
    (hl : ∀ ζ : ι → Circle, StateFamily.Admissible (fun i => p i (ζ i))) (z : ι → ClosedUnitDisc) :
    StateFamily.Admissible (fun i => p i (z i)) where
  bounded := ⟨_, _, .of_forall fun i => hc i _ (z i).property⟩
  self_id := le_antisymm
    ((StateFamily.subharmonicProfile_defect hp hp (fun _ => id)).le_of_rim (fun ζ => (hl ζ).self_id.le) z)
    (StateFamily.defect_nonneg ..)
  self_neg := le_antisymm
    ((StateFamily.subharmonicProfile_defect hp hp (fun _ a => -a)).le_of_rim (fun ζ => (hl ζ).self_neg.le) z)
    (StateFamily.defect_nonneg ..)

private theorem liftLoop
    {p : ∀ i, ℂ → B.arena i (X i)}
    (hp : ∀ i, WHolo (p i) (closedBall 0 1))
    (hc : ∀ i z, z ∈ closedBall 0 1 → StateSpace.Caps 0 1 (p i z))
    (hs : ∀ ζ, StateFamily.Represents (fun i => p i (ζ i)) (loop ζ)) :
    ∃ y, Disc y ∧ (∀ ζ, y (rim ζ) = loop ζ) ∧
      ∀ z : ι → ClosedUnitDisc, StateFamily.Represents (fun i => p i (z i)) (y z) :=
  let hl := StateFamily.live_of_rim hp hc (fun ζ => (hs ζ).live)
  ⟨_, ⟨p, hp, hc, fun z => (hl z).represents⟩,
    (fun ζ => (hs ζ).eq), fun z => (hl z).represents⟩

private theorem extendLoop
    (p : ∀ i, C(Circle, B.arena i (X i)))
    (hc : ∀ i ζ, StateSpace.Caps 0 1 (p i ζ))
    (hs : ∀ ζ, StateFamily.Represents (fun i => p i (ζ i)) (loop ζ)) :
    ∃ y, Disc y ∧ (∀ ζ, y (rim ζ) = loop ζ) ∧
      StateFamily.Represents (fun i => wCenter (p i)) (y 0) := by
  have hc' (i) (z : ℂ) (hz : z ∈ closedBall 0 1) : StateSpace.Caps 0 1 (fill (p i) z) := by
    rcases disk_cases hz with h|⟨ζ,rfl⟩
    · rw [fill_eq h]
      exact StateSpace.caps_wCenter _ fun _ => hc i _
    · rw [fill_circle]; exact hc i _
  obtain ⟨y, hd, hr, he⟩ := liftLoop (loop := loop) (fun i => wholo_fill (p i)) hc'
    (fun ζ => by simpa only [fill_circle] using hs ζ)
  refine ⟨y, hd, hr, ?_⟩
  simpa using he 0

/-- Every hasContinuousRep loop extends to a disk, necessarily uniquely. -/
theorem HasContinuousRep.extend (h : HasContinuousRep loop) : ∃ y, Disc y ∧ ∀ ζ, y (rim ζ) = loop ζ :=
  let ⟨p, hp, hc, hs⟩ := h
  let ⟨y, hd, hr, _⟩ := extendLoop (fun i => ⟨p i, hp i⟩) hc hs
  ⟨y, hd, hr⟩

open Classical in
/-- Extend a loop with continuous representatives to a disc.
The default is the constant value at 1. -/
def extendBoundary (loop : (ι → Circle) → LimitState B X) : (ι → ClosedUnitDisc) → LimitState B X :=
  if h : HasContinuousRep loop then h.extend.choose else fun _ => loop 1

theorem HasContinuousRep.disc_extendBoundary (h : HasContinuousRep loop) : Disc (extendBoundary loop) := by
  rw [extendBoundary, dite_eq_left h]; exact h.extend.choose_spec.1

theorem HasContinuousRep.extendBoundary_rim (h : HasContinuousRep loop) (ζ) : extendBoundary loop (rim ζ) = loop ζ := by
  rw [extendBoundary, dite_eq_left h]; exact h.extend.choose_spec.2 _

theorem Disc.eq_extendBoundary (h : Disc x) (he : ∀ ζ, x (rim ζ) = loop ζ) (z) :
    x z = extendBoundary loop z :=
  have hc := h.hasContinuousRep.on_rim.congr he
  h.eq_of_rim hc.disc_extendBoundary (fun ζ => (he ζ).trans (hc.extendBoundary_rim ζ).symm) z

theorem StateFamily.represents_extendBoundary
    {p : ∀ i, ℂ → B.arena i (X i)}
    (hp : ∀ i, WHolo (p i) (closedBall 0 1))
    (hc : ∀ i z, z ∈ closedBall 0 1 → StateSpace.Caps 0 1 (p i z))
    (hs : ∀ ζ, StateFamily.Represents (fun i => p i (ζ i)) (loop ζ))
    (z) : StateFamily.Represents (fun i => p i (z i)) (extendBoundary loop z) := by
  obtain ⟨_, hd, hr, he⟩ := liftLoop hp hc hs
  rw [← hd.eq_extendBoundary hr]
  exact he z

theorem StateFamily.represents_extendBoundary_zero
    (p : ∀ i, C(Circle, B.arena i (X i)))
    (hc : ∀ i ζ, StateSpace.Caps 0 1 (p i ζ))
    (hs : ∀ ζ, StateFamily.Represents (fun i => p i (ζ i)) (loop ζ)) :
    StateFamily.Represents (fun i => wCenter (p i)) (extendBoundary loop 0) := by
  obtain ⟨_, hd, hr, he⟩ := extendLoop p hc hs
  rw [← hd.eq_extendBoundary hr]
  exact he

@[expose] section

/-- Reinterpolate from rim values. -/
def discExtension (x : (ι → ClosedUnitDisc) → LimitState B X) := extendBoundary (fun ζ => x (rim ζ))

/-- A family lying below the disc extension of its boundary values.
The comparison is required only on the given disc. -/
structure SubDisc (x : (ι → ClosedUnitDisc) → LimitState B X) : Prop where
  hasContinuousRep : HasContinuousRep x
  le : ∀ z, x z ≤ discExtension x z

/-- Super-disk (dual of SubDisc). -/
structure SuperDisc (x : (ι → ClosedUnitDisc) → LimitState B X) : Prop where
  hasContinuousRep : HasContinuousRep x
  ge : ∀ z, discExtension x z ≤ x z

end

theorem HasContinuousRep.disc_discExtension (h : HasContinuousRep x) : Disc (discExtension x) := h.on_rim.disc_extendBoundary

theorem HasContinuousRep.discExtension_rim (h : HasContinuousRep x) (ζ) : discExtension x (rim ζ) = x (rim ζ) :=
  h.on_rim.extendBoundary_rim _

theorem Disc.discExtension_eq (h : Disc x) (z) : discExtension x z = x z :=
  (h.eq_extendBoundary (fun _ => rfl) z).symm

theorem Disc.subDisc (h : Disc x) : SubDisc x :=
  ⟨h.hasContinuousRep, fun z => (h.discExtension_eq z).ge⟩

theorem Disc.superDisc (h : Disc x) : SuperDisc x :=
  ⟨h.hasContinuousRep, fun z => (h.discExtension_eq z).le⟩

theorem disc_iff : Disc x ↔ SubDisc x ∧ SuperDisc x :=
  ⟨fun h => ⟨h.subDisc, h.superDisc⟩,
   fun ⟨h,k⟩ => h.hasContinuousRep.disc_discExtension.congr (fun z => (k.ge z).antisymm (h.le z))⟩

theorem HasContinuousRep.map_discExtension (h : HasContinuousRep x) (k : HasContinuousRep y)
    {f : ∀ i, X i → Y i}
    (hr : ∀ ζ, LimitState.Map f (x (rim ζ)) (y (rim ζ))) (z) :
    LimitState.Map f (discExtension x z) (discExtension y z) :=
  h.disc_discExtension.map_of_rim k.disc_discExtension
    (fun ζ => by rw [h.discExtension_rim, k.discExtension_rim]; exact hr ζ) z

theorem HasContinuousRep.discExtension_le (h : HasContinuousRep x) (k : HasContinuousRep x')
    (hr : ∀ ζ, x (rim ζ) ≤ x' (rim ζ)) (z) :
    discExtension x z ≤ discExtension x' z :=
  h.disc_discExtension.le_of_rim k.disc_discExtension
    (fun ζ => by rw [h.discExtension_rim, k.discExtension_rim]; exact hr ζ) z

theorem HasContinuousRep.discExtension_pack (h : HasContinuousRep x) (k : HasContinuousRep y) (z) :
    discExtension (fun z => (x z).pack (y z)) z =
      (discExtension x z).pack (discExtension y z) :=
  (h.pack k).disc_discExtension.eq_of_rim (h.disc_discExtension.pack k.disc_discExtension)
    (fun ζ => by rw [(h.pack k).discExtension_rim, h.discExtension_rim, k.discExtension_rim]) z

theorem SubDisc.pack (h : SubDisc x) (k : SubDisc y) :
    SubDisc (fun z => (x z).pack (y z)) := by
  refine ⟨h.hasContinuousRep.pack k.hasContinuousRep, fun z => ?_⟩
  rw [h.hasContinuousRep.discExtension_pack k.hasContinuousRep]
  exact LimitState.pack_mono (h.le z) (k.le z)

theorem SuperDisc.pack (h : SuperDisc x) (k : SuperDisc y) :
    SuperDisc (fun z => (x z).pack (y z)) := by
  refine ⟨h.hasContinuousRep.pack k.hasContinuousRep, fun z => ?_⟩
  rw [h.hasContinuousRep.discExtension_pack k.hasContinuousRep]
  exact LimitState.pack_mono (h.ge z) (k.ge z)

theorem SubDisc.disc (h : SubDisc x) {a : RealGerm B.U} (hl : ∀ z, (x z).length = a) :
    Disc x := by
  have g := h.hasContinuousRep.disc_discExtension
  have e := g.length_of_rim (a := a) fun ζ => by rw [h.hasContinuousRep.discExtension_rim, hl]
  exact g.congr fun z =>
    (LimitState.eq_of_length_le (h.le z) ((e z).trans (hl z).symm).le).symm

theorem SuperDisc.disc (h : SuperDisc x) {a : RealGerm B.U} (hl : ∀ z, (x z).length = a) :
    Disc x := by
  have g := h.hasContinuousRep.disc_discExtension
  have e := g.length_of_rim (a := a) fun ζ => by rw [h.hasContinuousRep.discExtension_rim, hl]
  exact g.congr fun z =>
    LimitState.eq_of_length_le (h.ge z) ((e z).trans (hl z).symm).ge
