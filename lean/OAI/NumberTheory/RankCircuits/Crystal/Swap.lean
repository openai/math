module
-- OAI.NumberTheory.EllipticRank changes: pointed observation in Pod.
public import OAI.NumberTheory.RankCircuits.Crystal.Spin
public import OAI.NumberTheory.RankCircuits.Crystal.Quilt

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
namespace Wire
open EC
open Igneous (Rack)

variable {E : Env} {r : Rack} {u : Job E}
open Equiv (Perm)
open Igneous.Rack (advance observe packCell cellShift)

abbrev Header (r : Rack) (u : Job E) := Deck.Header (r.step u)
abbrev Tail (r : Rack) (u : Job E) := Deck.Tail (r.step u)
abbrev Resid (r : Rack) (u : Job E) := Deck.Resid (r.step u)

lemma residual_card (r : Rack) (u : Job E) :
    Nat.card (Resid r u) = (r.step u)^48 := by
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, ← pow_add]

def zipOfCard {X Y : Type} [Finite X] [Finite Y]
    (h : Nat.card X = Nat.card Y) : X ≃ Y :=
  (Finite.equivFinOfCardEq h).trans (Finite.equivFinOfCardEq rfl).symm

def packDrum (r : Rack) (u : Job E) : r.Dummy u ≃ Resid r u :=
  zipOfCard (by rw [residual_card, Nat.card_eq_fintype_card, ZMod.card])

def header (d : r.Dummy u) : Header r u := (packDrum _ _ d).1

variable {a b : StdDuet r} (h : a.Next b)

include h

lemma b_out (i) : Outside a (b.slot i) := fun j => h.ne j i
lemma a_out (i) : Outside b (a.slot i) := fun j => (h.ne i j).symm

lemma cut_step (u : Job E) :
    r.cut u b.1 = r.step u ^ 12 * r.cut u a.1 := by
  unfold Rack.cut
  rw [show b.1.val = a.1.val + 1 from h, ← pow_add]; ring

lemma side_step (u : Job E) :
    r.side u a.1 = r.side u b.1 * r.step u ^ 12 := by
  apply Nat.eq_of_mul_eq_mul_right (NeZero.pos (r.cut u a.1))
  rw [Rack.side_cut, mul_assoc, ← cut_step h, Rack.side_cut]

omit h in
lemma block_ne {a b : StdDuet r} (h : ∀ i, Outside a (b.slot i)) (v : Cord r u) :
    block b (thread a v) = 0 :=
  funext fun _ => funext fun i => thread_out _ _ (h i) _

lemma block_ab (v : Cord r u) : block b (thread a v) = 0 := block_ne (b_out h) v
lemma block_ba (v : Cord r u) : block a (thread b v) = 0 := block_ne (a_out h) v

omit h in
lemma write_ne {a b : StdDuet r} (h : ∀ i, Outside a (b.slot i))
    (v : Note u a) (x) : listen b (write a v x) = listen b x :=
  funext fun i => write_out _ _ _ (h i)

def slicer (u : Job E) : Note u a ≃ r.Dummy u × Note u b :=
  zipOfCard (by
    rw [pair_card, Nat.card_prod, Nat.card_congr (packDrum ..), residual_card, pair_card,
      side_step h]; ring)

def remnant (n : Note u a) : r.Dummy u := (slicer h u n).1
def nub (n : Note u a) : Header r u := header (remnant h n)
def port (n : Note u a) : Note u b := (slicer h u n).2

/-- Swap on packets underlying the Deck reservoir promotion. Fixed. -/
def sw (x : r.Packet u) : r.Packet u :=
  kit (lid x)
    (write a ((slicer h u).symm (drum x, note b x))
     (write b (port h (note a x)) (lines x)))
    (remnant h (note a x))

variable (x : r.Packet u)

@[simp] lemma lid_sw : lid (sw h x) = lid x := rfl

lemma sw_out (k) (ha : Outside a k) (hb : Outside b k) :
    lines (sw h x) k = lines x k := by
  change write a _ _ _ = _
  rw [write_out _ _ _ ha, write_out _ _ _ hb]

@[simp] lemma drum_sw : drum (sw h x) = remnant h (note a x) := rfl

lemma note_a_sw :
    note a (sw h x) = (slicer h u).symm (drum x, note b x) :=
  listen_write ..

lemma note_b_sw : note b (sw h x) = port h (note a x) := by
  change listen b (write a _ _) = _
  rw [write_ne (b_out h), listen_write]

lemma remnant_sw :
    remnant h (note a (sw h x)) = drum x := by
  rw [remnant, note_a_sw, Equiv.apply_symm_apply]

lemma port_sw :
    port h (note a (sw h x)) = note b x := by
  rw [port, note_a_sw, Equiv.apply_symm_apply]

omit h in
lemma both_lines {x y : r.Packet u}
    (ha : note a x = note a y)
    (hb : note b x = note b y)
    (ho : ∀ k, Outside a k → Outside b k → lines x k = lines y k) :
    lines x = lines y := by
  refine notes_ext a ha ?_
  intro k hk
  rcases in_or_out b k with ⟨i,rfl⟩|k
  · exact congrFun hb i
  · exact ho _ hk k

lemma sw_twice : sw h (sw h x) = x := by
  refine packet_ext rfl (both_lines (a:=a) (b:=b) ?_ ?_ ?_) ?_
  · rw [note_a_sw, drum_sw, note_b_sw]; exact (slicer h u).symm_apply_apply _
  · rw [note_b_sw, port_sw]
  · intro k ha hb; rw [sw_out _ _ _ ha hb, sw_out _ _ _ ha hb]
  · rw [drum_sw, remnant_sw]

def swingPacket (u : Job E) : Perm (r.Packet u) where
  toFun := sw h
  invFun := sw h
  left_inv := sw_twice h
  right_inv := sw_twice h

def swing (u : Job E) : Perm (r.Cell u) := relay 1 (swingPacket h u)

lemma swing_obs (c : r.Cell u) :
    observe (swing h u c) = Rack.hearPod (swingPacket h u) (observe c) :=
  relay_obs ..

lemma sw_flat (ρ : r.Registry u) (ha : block a ρ = 0) (hb : block b ρ = 0) :
    sw h (advance ρ x) = advance ρ (sw h x) := by
  refine packet_ext rfl (both_lines (a:=a) (b:=b) ?_ ?_ ?_) ?_
  · rw [note_a_sw, drum_advance, flat_note _ hb, flat_note _ ha, note_a_sw]
  · rw [note_b_sw, flat_note _ ha, flat_note _ hb, note_b_sw]
  · intro k ea eb
    rw [sw_out _ _ _ ea eb, lines_advance, lines_advance, lid_sw, Pi.add_apply, Pi.add_apply,
      sw_out _ _ _ ea eb]
  · rw [drum_sw, flat_note _ ha, drum_advance, drum_sw]

lemma swing_flat (ρ : r.Registry u) (ha : block a ρ = 0) (hb : block b ρ = 0) :
    Commute (swing h u) (cellShift ρ) := by
  rw [shift_relay]
  exact relay_comm _ _ _ _ (Commute.one_left _) (Equiv.ext fun _ => sw_flat _ _ _ ha hb)

omit h

/--
A warp certifying suitable split on the source letters.
Header unchanged under step-powers; port translated as at next visible level.
-/
structure Unravels (U : Duo u →+ Duo u) (w : Perm (Note u a)) : Prop where
  blind : ∀ x y, nub h (w (x + r.step u ^ 12 • y)) = nub h (w x)
  tag : ∀ x z, nub h (w (x + emit a (U z))) = nub h (w x)
  port : ∀ x z, Wire.port h (w (x + emit a (U z))) =
    Wire.port h (w x) + emit b z

section

variable (r u)

/-- Every master endomorphism restricts per level. -/
def dial (l : r.Level) :
    Module.End ℤ (Grid u.d) →+* Module.End ℤ (r.Letter u l) where
  toFun f := AddMonoidHom.toIntLinearMap {
    toFun x := ⟨f (listenIn _ _ _ x), by
      have : r.side u l • f (listenIn r u l x) = 0 := by
        rw [← map_nsmul, ← map_nsmul, Grid.killed, map_zero, map_zero]
      exact congrArg Subtype.val this⟩
    map_zero' := listenIn_inj r u l (map_zero f)
    map_add' x y := listenIn_inj r u l (map_add f (listenIn r u l x) (listenIn r u l y))
  }
  map_one' := by apply LinearMap.ext; intro x; rfl
  map_zero' := by apply LinearMap.ext; intro x; rfl
  map_add' _ _ := by apply LinearMap.ext; intro x; rfl
  map_mul' _ _ := by apply LinearMap.ext; intro x; rfl

lemma dial_chop (l : r.Level) (f) (x) :
    dial r u l f (r.chop u l x) = r.chop u l (f x) :=
  listenIn_inj _ _ _ (map_nsmul f (r.cut u l) x)
end

lemma dial_act {R : Type*} [CommRing R] (f : R →+* Module.End ℤ (Grid u.d))
    (A : Square R) (x) :
    act ((dial r u a.1).comp f) A (emit a x) = emit a (act f A x) := by
  funext i
  rw [act_apply]
  change dial r u a.1 (f _) (r.chop _ _ _) + dial r u a.1 (f _) (r.chop _ _ _) =
    r.chop _ _ (act f A x i)
  rw [dial_chop, dial_chop, act_apply, map_add]

include h

lemma step_emit (z : Duo u) (i) :
    project _ _ (side_step h u) (emit a z i) = emit b z i := by
  apply Subtype.ext
  change _ • r.cut u a.1 • _ = r.cut u b.1 • _
  rw [cut_step h, mul_smul]

lemma unravels_exists {R : Type*} [CommRing R] (f : R →+* Module.End ℤ (Grid u.d))
    (W : Suede R) :
    ∃ w, Unravels h (act f (W.mat (r.step u))).toAddMonoidHom w := by
  obtain ⟨H⟩ := hand_exists ((dial r u a.1).comp f) W _ _ (side_step h u)
  let w : Perm (Note u a) := H.split.trans
    (((packDrum ..).symm.prodCongr (Equiv.refl _)).trans (slicer h u).symm)
  have nw (x) : nub h (w x) = (H.split x).1.1 := by
    simp [nub, header, remnant, w]
  have pw (x) : port h (w x) = (H.split x).2 := by simp [port, w]
  refine ⟨w, fun x y => ?_, fun x z => ?_, fun x z => ?_⟩
  · rw [nw, nw, H.blur]
  · change nub h (w (x + emit a (act f _ z))) = _
    rw [nw, nw, ← dial_act, H.read]
  · change port h (w (x + emit a (act f _ z))) = _
    rw [pw, pw, ← dial_act]
    funext i; rw [H.move, step_emit h]; rfl

end OAI.NumberTheory.RankCircuits.Crystal.Deck.Wire
