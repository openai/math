module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Zipper
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.SkinPages

/-!
# Splicing the tape

* Scalar jack (p-power) and pick. Zippers for their two composites.
* Vector zippers with sections provided by a Fill.
* Scalar suffix excursion for high helpers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

open SetTheory.Langlands

open Function

variable {p : ℕ} [Fact p.Prime]

namespace Splicing

open ArithmeticGeometry.Langlands

variable {k b : ℕ} (h : k ≤ b)

def place (b : ℕ) (x : ReelDigit p k) : ReelDigit p b := (reelMod x).val

lemma place_zero : place b (0 : ReelDigit p k) = 0 := by simp [place]

lemma recover (x : ReelDigit p k) : Word.reduce h (place b x) = x := by
  apply reelMod.injective
  rw [place, map_natCast, map_natCast, ZMod.natCast_zmod_val]

lemma place_few (b) : FewAdd 2 (place b (p := p) (k := k)) := by
  apply Few.of_subset (S := {0, -(↑(p^k : ℕ) : ReelDigit p b)})
  · rintro ⟨x, y⟩
    simp only [place, map_add, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases lt_or_ge ((reelMod x).val + (reelMod y).val) (p^k) with e | e
    · left
      rw [ZMod.val_add_of_lt e, Nat.cast_add]
      abel
    · right
      rw [ZMod.val_add_of_le e, Nat.cast_sub e, Nat.cast_add]
      abel
  · apply (Set.encard_insert_le ..).trans
    rw [Set.encard_singleton, one_add_one_eq_two, Nat.cast_ofNat]

def knot : Zipper (ReelDigit p b) :=
  .head (Word.reduce h).toAddMonoidHom (place b) place_zero (recover h)

lemma knot_f (x : ReelDigit p b) : (knot h).f x = place b (Word.reduce h x) := rfl

lemma knot_pos (x y : ReelDigit p b) :
    (knot h).pos.part.same x y ↔ Word.reduce h x = Word.reduce h y :=
  Zipper.head_pos (Word.reduce h).toAddMonoidHom ..

lemma knot_card : Nat.card (knot h (p := p)).Part = p ^ k := by
  rw [knot, Zipper.head_card, reelCard]

lemma knot_few : FewAdd 2 (knot h (p := p)).f :=
  (place_few b).precomp (Word.reduce h)

def bobbin (k : ℕ) : Zipper (ReelDigit p b) :=
  (knot (Nat.sub_le b k)).compl

lemma bobbin_few (k : ℕ) : FewAdd 2 (bobbin k (p := p) (b := b)).f :=
  Zipper.fewAdd_compl _ (knot_few _)

lemma bobbin_exists (x : ReelDigit p b) :
    ∃ y, Word.incl h y = (bobbin k).f x := by
  apply (Word.exact_incl_reduce h (Nat.sub_le b k) (Nat.add_sub_of_le h) _).mp
  rw [bobbin, Zipper.compl_f, knot_f, map_sub, recover, sub_self]

def unwind (x : ReelDigit p b) := (bobbin_exists h x).choose

lemma incl_unwind (x : ReelDigit p b) :
    Word.incl h (unwind h x) = (bobbin k).f x := (bobbin_exists h x).choose_spec

lemma unwind_incl (x : ReelDigit p k) : unwind h (Word.incl h x) = x := by
  apply Word.incl_injective h
  rw [incl_unwind, bobbin, Zipper.compl_f, knot_f,
    (Word.exact_incl_reduce h (Nat.sub_le b k) (Nat.add_sub_of_le h) _).mpr ⟨x, rfl⟩,
    place_zero, sub_zero]

lemma unwind_few : FewAdd 2 (unwind h (p := p)) := by
  apply FewAdd.of_postcomp (Word.incl h) (Word.incl_injective h)
  simp_rw [incl_unwind]
  exact bobbin_few _

def pick (x : ReelDigit p b) := place b (unwind h x)

def jack (k : ℕ) : ReelDigit p b →+ ReelDigit p b where
  toFun x := (p : ReelDigit p b) ^ (b-k) * x
  map_zero' := mul_zero _
  map_add' _ _ := mul_add ..

lemma jack_app (k) (x : ReelDigit p b) : jack k x = (p : ReelDigit p b) ^ (b-k) * x := rfl

lemma jack_eq (x : ReelDigit p b) : jack k x = Word.incl h (Word.reduce h x) := by
  rw [Word.incl_reduce, resChar_padic]; rfl

lemma pick_zero : pick h (p := p) 0 = 0 := by
  rw [pick, ← map_zero (Word.incl h), unwind_incl, place_zero, map_zero]

lemma pick_few : FewAdd 8 (pick h (p := p)) :=
  (place_few b).comp (unwind_few h)

lemma jack_knot (x : ReelDigit p b) : jack k ((knot h).f x) = jack k x := by
  rw [jack_eq h, knot_f, recover, ← jack_eq]

lemma pick_jack (x : ReelDigit p b) : pick h (jack k x) = (knot h).f x := by
  rw [jack_eq h, pick, unwind_incl, knot_f]

lemma jack_pick (x : ReelDigit p b) : jack k (pick h x) = (bobbin k).f x := by
  rw [jack_eq h, pick, recover, incl_unwind]

def knots (I : Type) : Zipper (Canister p I b) := .array fun _ => knot h

lemma knots_pos {I} (x y : Canister p I b) :
    (knots h I).pos.part.same x y ↔ trim h x = trim h y := by
  rw [Zipper.pos_same, funext_iff, funext_iff]
  refine forall_congr' fun i => ?_
  rw [knots, Zipper.array_f, Zipper.array_f, ← Zipper.pos_same, knot_pos]
  rfl

lemma trim_knots {I} (x : Canister p I b) : trim h ((knots h I).f x) = trim h x :=
  (knots_pos ..).mp ((Zipper.pos_same ..).mpr ((knots h I).twice x))

end Splicing

namespace Blocks

variable {B : Blocks p} {s : Stage} {ε : ℝ} (t : B.Skins s ε)

namespace Fill
variable {k} (g : B.Fill s k)

def coil : Zipper (B.Letter s.b) :=
  .head (trim g.le) g.put g.put_zero g.trim_put

lemma coil_f (x) : g.coil.f x = g.put (trim g.le x) := rfl

lemma trim_coil (x) : trim g.le (g.coil.f x) = trim g.le x := g.trim_put _

lemma knots_coil (x) :
    (Splicing.knots g.le _).f (g.coil.f x) = (Splicing.knots g.le _).f x := by
  rw [← Zipper.pos_same, Splicing.knots_pos, trim_coil]

lemma coil_knots (x) :
    g.coil.f ((Splicing.knots g.le _).f x) = g.coil.f x := by
  rw [coil_f, Splicing.trim_knots]; rfl

lemma tail_coil (x) :
    trailing (Nat.sub_le s.b k) (g.pattern.tail x) = g.coil.compl.f x :=
  g.pattern.trailing_tail x

lemma tail_zero : g.pattern.tail 0 = 0 := by
  apply trailing_injective (Nat.sub_le s.b k)
  rw [tail_coil, Zipper.zero, map_zero]

lemma turn_pos (x y) :
    g.coil.compl.pos.part.same x y ↔ g.pattern.tail x = g.pattern.tail y := by
  rw [Zipper.pos_same, ← tail_coil, ← tail_coil, (trailing_injective _).eq_iff]

def toll : ℕ := (g.carries g 1).ncard

lemma put_few : FewAdd g.toll g.put := by
  rw [FewAdd, Few.iff_ncard]
  exact Set.ncard_le_ncard (Set.range_subset_iff.mpr fun _ => g.defect_mem ..) (Set.toFinite _)

lemma coil_few : FewAdd g.toll g.coil.f :=
  g.put_few.precomp (trim g.le)

lemma tail_few : FewAdd g.toll g.pattern.tail := by
  apply FewAdd.of_postcomp (trailing (Nat.sub_le s.b k)) (trailing_injective _)
  simp_rw [tail_coil]
  exact g.coil.fewAdd_compl g.coil_few

end Fill

namespace Helper
variable {j : Fin B.r} (r : B.Helper j) (u : B.Y) {k : ℕ}

def up : ReelDigit p k →+ Canister p B.X k where
  toFun z := Pi.single (j,u) (Ring.inverse (spool k (r.a u (j,u))) * z)
  map_zero' := by rw [mul_zero, Pi.single_zero]
  map_add' _ _ := by rw [mul_add, Pi.single_add]

lemma whirl_up (z : ReelDigit p k) :
    whirl r.a (r.up u z) u = z := by
  change whirl r.a (Pi.single _ (_ * z)) u = _
  rw [whirl_single, ← mul_assoc, Ring.mul_inverse_cancel _ (r.isUnit k u), one_mul]

lemma value_zero : r.value t u 0 = 0 := by
  rw [value, map_zero, Fill.tail_zero]; rfl

def upHigh (s : Stage) :
    ReelDigit p (s.b-s.kx) →+ Canister p B.X s.b :=
  (trailing (Nat.sub_le _ _)).comp (r.up u)

lemma high_add (x z) : r.value t u (x + r.upHigh u s z) = r.value t u x + z := by
  rw [upHigh, AddMonoidHom.comp_apply, value_trailing, whirl_up]

def peep : Zipper (Canister p B.X s.b) :=
  .excursion _ _ (value_zero t r u) (high_add t r u)

lemma peep_pos (x y) :
    (r.peep t u).pos.part.same x y ↔ r.value t u x = r.value t u y :=
  Zipper.excursion_pos ..

lemma peep_few : FewAdd t.x.toll (r.peep t u).f :=
  ((t.x.tail_few.precomp (whirl r.a)).postcomp
    (Pi.evalAddMonoidHom _ u)).postcomp (r.upHigh u s)

end Helper

lemma Skins.x_toll : Real.log t.x.toll ≤ ε * s.b := t.x_small
lemma Skins.y_toll : Real.log t.y.toll ≤ ε * s.b := t.y_small

end Blocks
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
