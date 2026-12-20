module

public import OAI.NumberTheory.ShaFiniteness.Rebuild.Grade
public import OAI.NumberTheory.ShaFiniteness.Tape.Bridge

/-!
# Pack image criterion

Here a candidate basic square is equipped with slot and section cuts
capturing certain output data of a measured limit. The criterion specifies
only what we need to pass to the **intrinsic** folded square structure.
For example it does not ask for vertical tower identifications across
the limit. Instead we'll identify solutions in the output inductively
along histories.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]

namespace Pack

variable (P : Pack D)

/-- Shadow image of the bin pack inside an exact basic square. -/
structure Image (S : Square D) where
  slot : ∀ s, P.Cuts → (S.slot s).obj.Cut
  lower (s) : slot s P.lo = ⊥
  upper (s) : slot s P.hi = ⊤
  grade (s) {X Y} (hx : P.Good X) (hy : P.Good Y) {T : D.R} (ht : T.Good D.n) :
    slot s (P.ker T X Y) = slot s X ⊓ ((S.slot s).vert T).comap (slot s Y) ∧
    slot s (P.img T X Y) = ((S.slot s).vert T).map (slot s X) ⊔ slot s Y
  split (s) {X} (hx : P.Good X) : (S.slot s).Split (slot s X)
  branch (s σ) {X} (hx : P.Good X) :
    len ((S.slot s).branch σ (slot s X)) = s.val.width / D.g * P.length X
  cal (s σ) {X} (hx : P.Bounded X) : (S.slot s).Cal ((S.slot s).branch σ (slot s X))
  sect : P.Hist → P.Cuts → S.Sections
  count {B} (k : P.Valid B) {X} (hx : P.Bounded X) (w) :
    len (sect B X w) = P.count B X w

  modules {B} (k : P.Valid B) {X} (hx : P.Bounded X) : S.Module (sect B X)
  neutral {B} (k : P.Valid B) {X} (hx : P.Bounded X) : S.Neutral (sect B X)
  inside {B} (k : P.Valid B) {X} (hx : P.Bounded X) : sect B X ≤ sect B P.hi
  ev {B} (k : P.Valid B) {X} (hx : P.Bounded X) (s w) :
    (S.ev s w).map (sect B X w) ≤ slot s X
  kernel {B} (k : P.Valid B) (s w) :
    len (sect B P.hi w ⊓ (S.ev s w).ker) =
      len (sect B P.hi (w - s.val.width))
  closed {B} (k : P.Valid B) : S.PrefixClosed (sect B P.hi)
  reflect {B} (k : P.Valid B) {X} (hx : P.Bounded X)
      {f : D.R} (hf : f.Good D.n) (hs : f.Scalar) (hne : f ≠ 0)
      {v w} (hw : v + f.cost D.n ≤ w) :
    sect B P.hi v ⊓ (S.send f v w).comap (sect B X w) = sect B X v
  anchor {m B} (k : P.Valid (m :: B)) : sect B m.X ≤ sect (m :: B) P.hi
  clear {m B} (k : P.Valid (m :: B)) {f} (hf : D.Clears m.v m.d f) (w) :
    (S.send f (w - m.cost) w).map (sect B P.hi (w - m.cost)) ≤ sect (m :: B) P.hi w

namespace Image

variable {P} {S : Square D} (I : P.Image S) {X Y : P.Cuts} {T : D.R}

def seq (X : P.Cuts) : S.LongSeq := fun n => I.slot (S.long n) X

/-- Realizing the packed lattice in the intrinsic register. -/
def lift (X) := S.tape.take (I.seq X)

theorem len_slot (s) (hx : P.Good X) : len (I.slot s X) = s.val.width * P.length X := by
  rw [(I.split s hx).len]
  simp only [I.branch s _ hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, D.card_br]
  field_simp [D.g_pos.ne']

theorem len_lift (hx : P.Good X) : len (I.lift X) = P.length X := by
  apply S.tape.len_take
  refine tendsto_const_nhds.congr fun n => ?_
  rw [seq,I.len_slot _ hx,S.long_width]
  field_simp

theorem lift_lo : I.lift P.lo = ⊥ := by
  have h : I.seq P.lo = ⊥ := funext fun _ => I.lower _
  rw [lift,h,S.tape.take_bot]

theorem lift_hi : I.lift P.hi = ⊤ := by
  have h : I.seq P.hi = ⊤ := funext fun _ => I.upper _
  rw [lift,h,S.tape.take_top]


theorem lift_img (hx : P.Good X) (hy : P.Good Y) (ht : T.Good D.n) :
    I.lift (P.img T X Y) = (S.tape.act T).map (I.lift X) ⊔ I.lift Y := by
  unfold lift
  rw [← S.tape.take_act ht.rat,← S.tape.take_sup]
  exact congrArg _ (funext fun n => (I.grade (S.long n) hx hy ht).2)

theorem lift_ker (hx : P.Good X) (hy : P.Good Y) (ht : T.Good D.n) :
    I.lift (P.ker T X Y) = I.lift X ⊓ (S.tape.act T).comap (I.lift Y) := by
  apply eq_of_len_eq
  · apply le_inf
    · exact S.tape.take_mono fun n => ((I.grade (S.long n) hx hy ht).1.le.trans inf_le_left)
    · rw [← (S.tape.act T).gc,lift,← S.tape.take_act ht.rat]
      exact S.tape.take_mono fun n => (Stage.Obj.Hom.gc ..).mpr
        ((I.grade (S.long n) hx hy ht).1.le.trans inf_le_right)
  · let s := S.long 0
    have l Z (hz : P.Good Z) : len (I.lift Z) = len (I.slot s Z) := by
      simp [s,I.len_lift hz,I.len_slot _ hz,S.long_width]
    apply add_right_cancel (b := len ((S.tape.act T).map (I.lift X) ⊔ I.lift Y))
    rw [(S.tape.act T).len_grade,← I.lift_img hx hy ht,
      l _ (hx.ker hy ht.rat),l _ (hx.img hy ht.rat),l _ hx,l _ hy,
      (I.grade s hx hy ht).1,(I.grade s hx hy ht).2,Stage.Obj.Hom.len_grade]


theorem lift_inf (hx : P.Good X) (hy : P.Good Y) :
    I.lift (X ⊓ Y) = I.lift X ⊓ I.lift Y := by
  simpa [S.tape.act_one] using I.lift_ker hx hy Op.good_one

theorem lift_sup (hx : P.Good X) (hy : P.Good Y) :
    I.lift (X ⊔ Y) = I.lift X ⊔ I.lift Y := by
  simpa [S.tape.act_one] using I.lift_img hx hy Op.good_one

theorem slot_le (hx : P.Good X) (hy : P.Good Y) (s)
    (h : I.lift X ≤ I.lift Y) : I.slot s X ≤ I.slot s Y := by
  rw [← inf_eq_left]
  apply eq_of_len_eq inf_le_left
  have e : I.slot s (X ⊓ Y) = I.slot s X ⊓ I.slot s Y := by
    simpa using (I.grade s hx hy Op.good_one).1
  rw [← e,I.len_slot s (hx.inf hy),I.len_slot s hx,
    ← I.len_lift hx,← I.len_lift (hx.inf hy),I.lift_inf hx hy,inf_eq_left.mpr h]

theorem sp (hx : P.Good X) (k : ∀ i, (P.S i.1).tape.Sp (X i)) : S.tape.Sp (I.lift X) := by
  intro T ht hp
  rw [Tape.Stable,← sup_eq_right,← I.lift_img hx hx ht]
  apply congrArg
  funext i
  rw [img,action, Op.rename_pure _ hp]
  exact sup_eq_right.mpr (k i ht hp)


theorem lift_gate (hx : P.Good X) (g) :
    I.lift (fun i => ((P.S i.1).tape.act (Op.gate (P.e g))).map (X i)) =
      (S.tape.act (Op.gate g)).map (I.lift X) := by
  have h := I.lift_img hx P.good_lo (Op.good_gate g)
  rw [I.lift_lo, sup_bot_eq] at h
  rw [← h]
  apply congrArg
  funext i
  rw [img,action,Op.rename_gate]
  refine (sup_eq_left.mpr ?_).symm
  let t := (P.S i.1).tape
  let f := t.act (Op.gate (P.e g))
  have e : f.map (P.lo i) = P.lo i := by
    apply eq_of_len_eq ((P.resp i).stable_lo g)
    exact Stage.Obj.Hom.len_map_of_injective (t.act_gate_bijective _).1 _
  exact e.ge.trans (f.map_mono (hx i).lo)

theorem le_sat {B} (k : P.Valid B) (hx : P.Bounded X) :
    I.sect B X ≤ S.tape.sat (I.lift X) :=
  S.tape.le_sat_of_neutral (I.modules k hx) (I.neutral k hx)
    (S.tape.take_mono fun n => I.ev k hx (S.long n) _)


theorem small (hx : P.Bounded X) : S.tape.Small (I.lift X) := by
  refine ⟨- P.degree [] X, fun w => ?_⟩
  have nn : 0 ≤ P.length X := hx.good.rank.nonneg fun i => (hx.good i).wt_nonneg
  have h := len_mono (I.le_sat P.valid_nil hx w)
  rw [I.count P.valid_nil hx w] at h
  rw [I.len_lift hx.good]
  linear_combination h + P.valid_nil.lower hx w +
    mul_le_mul_of_nonneg_right (le_max_left w 0) nn

end Image
end Pack
end OAI.NumberTheory.ShaFiniteness
