module

public import OAI.NumberTheory.ShaFiniteness.Rebuild.Shadow
public import OAI.NumberTheory.ShaFiniteness.Rebuild.Image

/-!
# Shadow of packed sections
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]

namespace Pack.Portal
open StagePortal

variable {P : Pack D} {S : Square D} (T : P.Portal S)
variable {X Y : P.Cuts}

def sect (B : P.Hist) (X : P.Cuts) : S.Sections := fun w =>
  (T.vLink w).cut fun i => (P.b i).sect (P.run B i) (X i) w

variable {B : P.Hist} {f : D.R}

theorem count (k : P.Valid B) (hx : P.Bounded X) (w) :
    len (T.sect B X w) = P.count B X w :=
  ((T.vLink w).reads_len _).unique ((k.reads hx.good w).congr fun i =>
    ((k.run i).len_sect (hx.fine i) w).symm)

theorem neutral_sect (k : P.Valid B) (hx : P.Bounded X) : S.Neutral (T.sect B X) :=
  fun w => T.neutral w _ (Eventually.of_forall fun i =>
    (k.run i).neutral_sect (hx.fine i) w)

theorem inside (B) (hx : P.Good X) : T.sect B X ≤ T.sect B P.hi :=
  fun w => Link.cut_mono _ fun i => (P.b i).sect_mono _ (hx i).hi w

theorem ev (k : P.Valid B) (hx : P.Bounded X) (s w) :
    (S.ev s w).map (T.sect B X w) ≤ T.view s X := by
  rw [← T.map_ev,sect,← Link.cut_map]
  exact Link.cut_mono _ fun i => (k.run i).ev_sect (T.stamp s i) (hx.fine i) w


theorem kernel (k : P.Valid B) (hx : P.Bounded X) (s w) :
    len (T.sect B X w ⊓ (S.ev s w).ker) = len (T.sect B X (w - s.val.width)) := by
  unfold sect
  rw [← T.map_ev,← Link.cut_ker,← Link.cut_inf]
  refine ((T.vLink w).reads_len _).unique ((Link.reads_len ..).congr ?_)
  exact fun i => ((k.run i).kernel (T.stamp s i) (hx.fine i) w).symm

theorem send_scalar (hs : f.Scalar) (v w) :
    S.send f v w = (T.vLink v).map (T.vLink w) (fun i => (P.b i).send f v w) := by
  rw [← T.map_send]
  apply congrArg
  funext i
  change (P.b i).send (Op.rename P.e f) v w = _
  rw [Op.rename_pure P.e hs.pure]

theorem modules (k : P.Valid B) (hx : P.Bounded X) : S.Module (T.sect B X) := by
  intro f hf hs v w hw
  unfold sect
  rw [T.send_scalar hs,← Link.cut_map]
  exact Link.cut_mono _ fun i => (k.run i).scalar (hx.fine i) hf hs hw

theorem closed (k : P.Valid B) (hx : P.Bounded X) : S.PrefixClosed (T.sect B X) := by
  intro v w hw
  unfold sect
  rw [T.send_scalar Op.scalar_one',← Link.cut_comap]
  exact congrArg _ (funext fun i => (k.run i).closed (hx.fine i) hw)


theorem reflect (k : P.Valid B) (hx : P.Bounded X) (hf : f.Good D.n) (hs : f.Scalar)
    (hne : f ≠ 0) {v w} (hw : v + f.cost D.n ≤ w) :
    T.sect B P.hi v ⊓ (S.send f v w).comap (T.sect B X w) = T.sect B X v := by
  unfold sect
  rw [T.send_scalar hs,← Link.cut_comap,← Link.cut_inf]
  exact congrArg _ (funext fun i => (k.run i).reflect (hx.fine i) hf hs hne hw)

variable {m : Move D.K P.Cuts}

theorem anchor (k : P.Valid (m :: B)) : T.sect B m.X ≤ T.sect (m :: B) P.hi :=
  fun w => Link.cut_mono _ fun i => (k.run i).anchor w

theorem clear (k : P.Valid (m :: B)) (hf : D.Clears m.v m.d f) (w) :
    (S.send f (w - m.cost) w).map (T.sect B P.hi (w - m.cost)) ≤ T.sect (m :: B) P.hi w := by
  unfold sect
  rw [T.send_scalar hf.scalar,← Link.cut_map]
  exact Link.cut_mono _ fun i => (k.run i).clear hf (sub_add_cancel w m.cost).le

def image : P.Image S where
  slot := T.view
  lower := T.view_lo
  upper := T.view_hi
  grade s := T.view_grade s
  split s := T.split_view s
  branch s σ := T.len_branch s σ
  cal s σ _ hx := T.cal_branch s σ hx.good
  sect := T.sect
  count k := T.count k
  modules k := T.modules k
  neutral k := T.neutral_sect k
  inside _ _ hx := T.inside _ hx.good
  ev k := T.ev k
  kernel k := T.kernel k P.bounded_hi
  closed k := T.closed k P.bounded_hi
  reflect k _ hx := T.reflect k hx
  anchor := T.anchor
  clear k := T.clear k

end Pack.Portal
end OAI.NumberTheory.ShaFiniteness
