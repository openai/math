module

public import OAI.NumberTheory.Langlands.PP.Track
public import OAI.NumberTheory.Langlands.RawPP.Length.LengthExchange

@[expose] public section

namespace OAI.NumberTheory.Langlands.PP.Track

variable {C : Ac} {G : Type} [AddCommGroup G] {X : C}

section
variable {S : PP C} (t : S.Track) (L : S.Length G)

/-- Length induced on a subquotient by subtracting the length of the lower endpoint. -/
def length : t.pp.Length G where
  val {X} x := L x.val - L (t.lo X)
  bot := sub_self _
  add {X Y} f x := by
    rw [val_inf, val_pre, val_bot, val_map, ← inf_assoc,
      inf_eq_left.mpr (inf_le_left.trans x.upper)]
    rw [sub_add_sub_comm, L.exchange, add_sub_add_right_eq_sub]

@[simp] theorem length_val (x : t.pp.pred X) :
    t.length L x = L x.val - L (t.lo X) := rfl

@[simp] theorem length_gap (x y : t.pp.pred X) :
    (t.length L).gap x y = L.gap x.val y.val :=
  sub_sub_sub_cancel_right ..

@[simp] theorem length_dist (x y : t.pp.pred X) :
    (t.length L).dist x y = L.dist x.val y.val :=
  sub_sub_sub_cancel_right ..

variable [PartialOrder G] [IsOrderedAddMonoid G] {L}

theorem length_mono (h : L.Mono) : (t.length L).Mono :=
  fun _ _ _ e => sub_le_sub (h (val_le.mpr e)) le_rfl

theorem length_strict (h : L.Strict) : (t.length L).Strict :=
  fun _ _ _ e => (sub_lt_sub_iff_right _).mpr (h (val_lt.mpr e))

end

variable [PartialOrder G] [IsOrderedAddMonoid G] {S : RankPP C G} (t : S.Track)

/-- Ranked system of a subquotient. -/
@[instance_reducible] def rankPP : RankPP C G where
  toPP := t.pp
  len := t.length S.len
  strict := t.length_strict S.strict

theorem rankPP_toPP : t.rankPP.toPP = t.pp := rfl

theorem rankPP_len : t.rankPP.len = t.length S.len := rfl

end OAI.NumberTheory.Langlands.PP.Track
