module
-- OAI.NumberTheory.EllipticRank changes: Swap witnesses now terse recodings.
public import OAI.NumberTheory.RankCircuits.Crystal.Flyer
public import OAI.NumberTheory.RankCircuits.Crystal.Conga

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA

open Igneous Leaf

set_option synthInstance.maxSize 4096
variable {E : EC.Env} {a b : Duet}
variable {I J : Obj.{0}}

namespace Wire
open Equiv (Perm)
variable {r : Rack} {u : EC.Job E}

lemma warp_same (a : StdDuet r) (w : Perm (Wire.Note u a)) :
    ∀ x y, lines (warp a w x) = lines (warp a w y) ↔ lines x = lines y := by
  have g (f : Perm (Wire.Note u a)) (x y) (e : lines x = lines y) :
      lines (warp a f x) = lines (warp a f y) := by
    change write a (f (Wire.note a x)) (lines x) = write a (f (Wire.note a y)) (lines y)
    rw [Wire.note,Wire.note,e]
  intro x y; refine ⟨fun e => ?_, g _ _ _⟩
  have z := g w⁻¹ _ _ e
  rw [show warp a w⁻¹ = (warp a w)⁻¹ by exact Equiv.ext fun _ => rfl] at z
  simpa using z

end Wire

/-- For each input row there is a terse recoding of the observation, satisfying P. -/
def Relays (f : HPerm (Actor E)) (P : HPerm (Packet E) → Prop) :=
  ∀ (t : Tile) (r : Registry E), ∃ p, Terse p ∧ P p ∧
    ∀ i, ifst i = t → ifst (isnd i) = r → seen (f i) = hitEar p (seen i)

lemma Relays.mono {f : HPerm (Actor E)} {P Q} (h : Relays f P)
    (e : ∀ p, P p → Q p) : Relays f Q := by
  intro t r
  obtain ⟨p,a,b,c⟩ := h t r
  exact ⟨p,a,e _ b,c⟩

abbrev Swaps (f : HPerm (Actor E))
    (X : Packet E ⟶ᵢ I) (Y : Packet E ⟶ᵢ J) :=
  Relays f (fun p => Sends p X Y)

def KeepsMT (f : HPerm (Actor E)) :=
  (∀ i, ifst (f i) = ifst i) ∧
  Relays f (fun p => ∀ x, codon E (p x) = codon E x)

def Keeps (f : HPerm (Actor E)) :=
  KeepsMT f ∧ Swaps f (letterbook E) (letterbook E)

lemma sends_eq {p : HPerm (Packet E)} {X Y : Packet E ⟶ᵢ I}
    (e : ∀ x, Y (p x) = X x) : Sends p X Y :=
  fun x y => by rw [e,e]

variable (E) (h : Adjacent a b)

@[internal] def swayer : HPerm (Packet E) := ★[u := job E](Wire.swingPacket h u)

lemma swing_relays {P : HPerm (Packet E) → Prop} (hp : P (swayer E h)) : Relays (swing E h) P := by
  intro t r
  refine ⟨_,?_,hp,?_⟩
  · brief
  · intro i _ _
    standardize
    exact congrArg (fun c => c.2) (Wire.swing_obs h i.2)

lemma swing_reed : Swaps (swing E h) (reed E h) (drum E) := by
  apply swing_relays
  apply sends_eq
  standardize
  exact fun x => Wire.drum_sw _ _

lemma swing_drum : Swaps (swing E h) (drum E) (reed E h) := by
  apply swing_relays
  apply sends_eq
  standardize; intro x
  change Wire.reed _ (Wire.sw _ x) = _
  rw [Wire.reed, ← Wire.drum_sw, Wire.sw_twice]

lemma swing_flaglet : Swaps (swing E h) (flaglet E h) (pilot E) := by
  apply swing_relays
  apply sends_eq
  standardize; intro x
  exact congrArg Wire.header (Wire.drum_sw h x)

lemma swing_keepsMT : KeepsMT (swing E h) := by
  constructor
  · standardize; intro; rfl
  apply swing_relays
  standardize; intro; rfl

lemma swing_core : Swaps (swing E h) (core E h) (core E h) := by
  apply swing_relays
  standardize
  exact fun _ _ => ⟨fun e => (Wire.core_sw_same h).2 e, fun e => (Wire.core_sw_same h).1 e⟩

lemma move_relays (m : Move) {P : HPerm (Packet E) → Prop}
    (hp : ∀ t, P (movePacket E m t)) : Relays (moveActor E m) P := by
  intro t r
  exact ⟨_,by brief,hp t,by rintro i rfl _; exact seen_moveActor ..⟩

lemma move_pilot (m : Move) : Swaps (moveActor E m) (pilot E) (pilot E) := by
  apply move_relays; intro
  apply sends_eq; standardize; intro; rfl

lemma move_reed (m : Move) : Swaps (moveActor E m) (reed E h) (reed E h) := by
  apply move_relays; intro
  apply sends_eq; standardize; intro; rfl

lemma move_jacket (m : Move) : Swaps (moveActor E m) (jacket E) (jacket E) := by
  apply move_relays; intro t
  have aux (x) : jacket E (movePacket E m t x) = movePacket E m t (jacket E x) := by
    standardize; rfl
  standardize with aux; intro x y; rw [aux,aux,Equiv.apply_eq_iff_eq]

variable {E}

lemma spiral_relays (a) (f : CoupleAut E) {P : HPerm (Packet E) → Prop}
    (hp : P (playCell a f)) : Relays (spiral a f) P := by
  intro t r
  refine ⟨_,by brief,hp,?_⟩
  intro i _ _
  standardize
  exact congrArg (fun c => c.2) (Wire.spin_obs a f i.2)

lemma spiral_keeps (a) (f : CoupleAut E) : Keeps (spiral a f) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · standardize; intro; rfl
  · apply spiral_relays; standardize; intro; rfl
  · apply spiral_relays; standardize; exact Wire.warp_same _ _

end OAI.NumberTheory.RankCircuits.Crystal.Deck
