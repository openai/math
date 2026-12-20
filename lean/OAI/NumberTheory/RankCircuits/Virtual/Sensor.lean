module

public import OAI.NumberTheory.RankCircuits.Virtual.Value
public import OAI.NumberTheory.RankCircuits.Virtual.Recover

/-!
# Horizontal split at the crossing; sensor test soundness.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]


open Chip NumberField

variable {K α : Type} [Field K] {m : Sensor K α} {x : ℝ} {v : K →+* L}

def Integral (v : K →+* L) := ∀ i : 𝓞 K, ‖v i‖ ≤ 1

abbrev Interior (m : Sensor K α) (x) := x ∈ Ioo m.minus m.plus

lemma Interior.size (h : Interior m x) : 0 < m.size := by
  cash [h.1,h.2] unfold [Sensor.minus,Sensor.plus]

abbrev peak (m : Sensor K α) := (m.band.a+m.band.b)/2

lemma peak_pos (m : Sensor K α) : 0 < peak m := by cash [m.band.pos,m.band.pos'] unfold [peak]

abbrev rightH (m : Sensor K α) := -(m.band.a*m.size)
abbrev leftH (m : Sensor K α) := m.band.b*m.size

abbrev readVal (v : K →+* L) (m : Sensor K α) := fun i => v (m.read i)
abbrev readWord (S : Scene) (v : K →+* L) (m : Sensor K α) : Word S L α := .leaf (readVal v m)

namespace World
variable [Finite α] [Nonempty α] {W : World S v α}

open Fence

omit [Finite α] [Nonempty α] in
lemma holds_read (hr : W.c.Holds (S.core x) m.read) :
    W.c.Holds (S.core x) (readVal v m) := hr.comp (fun i => v i)

lemma value_read (hr : W.c.Holds (S.core x) m.read) :
    W.value x (readWord S v m) = W.val x (reading v m) :=
  W.value_leaf (holds_read hr)

/-- Signal supported on a half, representing there the sensor reading. -/
structure Piece (W : World S v α) (m : Sensor K α) (x : ℝ) {F : Frame S} (f : Fence F)
    (z : Sig S L α) : Prop where
  tap : W.Tap z (rod (S.core x) 0)
  steep : W.Steep z x f
  ne : f.b ≠ 0
  eq : W.e x F f.side (W.value x (readWord S v m)) = W.val x z

variable {F : Frame S} {f : Fence F} {z w : Sig S L α}

lemma Steep.fixed (h : W.Steep z x f) (ne : f.b ≠ 0) {y} (e : W.Eval y z) :
    W.e y F f.side (W.val y z) = W.val y z :=
  (e_fixed (Path.single f ne).cell).mpr ((keeps_singleton.mpr h).band (Path.single f ne) e)

lemma piece (ne : f.b ≠ 0) (hr : W.c.Holds (S.core x) m.read)
    (tz : W.Tap z (rod (S.core x) 0)) (sz : W.Steep z x f)
    (tw : W.Tap w (rod (S.core x) 0)) (sw : W.Steep w x f.flip)
    (add : reading v m = z + w) :
    W.Piece m x f z := by
  refine ⟨tz,sz,ne,?_⟩
  have nr : f.flip.b ≠ 0 := neg_ne_zero.mpr ne
  have zero : W.e x F f.side (W.val x w) = 0 :=
    (W.action x).disjoint_range F (Path.single _ ne).cell (Path.single _ nr).cell
      (fence_disjoint f) (sw.fixed nr tw.eval)
  rw [value_read hr, add, tz.eval.val_add tw.eval, map_add, zero, add_zero, sz.fixed ne tz.eval]

lemma slice (I : Integral v) (hr : W.c.Holds (S.core x) m.read) (F : Frame S) :
    ∃ z w, W.Piece m x (east F (peak m)) z ∧ W.Piece m x (west F (peak m)) w ∧
      reading v m = z + w := by
  have h : W.Tapped F (reading v m) {axis F x 0} := by
    refine tapped_singleton.mpr ?_
    rw [plot_axis]
    exact W.tap_leaf (holds_read hr) fun i => by simpa [readVal] using I (m.read i)
  have ax := Finset.mem_singleton_self (axis F x 0)
  have p : 0 < (east F (peak m)).b := peak_pos m
  obtain ⟨z,w,b,eq⟩ := split_exact h ax p.le (.inr ⟨rfl,_,rfl⟩)
  have l := b.left.on_axis ax
  have r := b.right.on_axis ax
  refine ⟨z,w,piece p.ne' hr l b.left_steep r b.right_steep eq,
    piece (neg_ne_zero.mpr p.ne') hr r b.right_steep l ?_ (eq.trans (add_comm ..)), eq⟩
  simpa using b.left_steep

/-- Expose a present sensor's recipe; after expansion the
sensor itself can be kept. -/
lemma sensor_taps (mem : m ∈ W.c.sensors) (pos : 0 < m.size) :
    ∃ z w, W.Tap z (rod (S.core m.plus) (rightH m)) ∧
      W.Tap w (rod (S.core m.minus) (leftH m)) ∧ reading v m = z+w := by
  obtain ⟨c,hc⟩ : ∃ c, W.c = c + Config.sensor m := by
    refine ⟨⟨W.c.records,W.c.sensors.erase m⟩,?_⟩
    ext1 <;> simp
    rw [add_comm,Multiset.singleton_add,Multiset.cons_erase mem]
  have good : c.Good := (Config.good_add.mp (hc ▸ W.good)).1
  let s : Shape S.Site := fun _ => sensorSplit S pos
  have p (n) : minus S m ∈ (s n).B.pairs := by simp [s,sensorSplit,Book.single,Book.pairs]
  have e : W.Exposes (name (reading v m) s) (reading v m) s := by
    apply Can.split (can_of (P:=fun _ => True) fun _ _ => trivial)
    refine fun t _ => ⟨by simp [reading,vars_ofFun], fun r hr => ?_⟩
    let a : Extra S _ _ _ := .split r (reading v m) s
    rw [hc, W.eng.free_sensor good pos (variableAt r) _, W.eng.sensor good pos r hr]
    have ha : a ∈ t + {a} := by simp
    exact Eventually.of_forall fun n =>
      ⟨⟨a,ha,.inl ⟨rfl,_,p n,fits_refl _⟩⟩,⟨a,ha,.inr ⟨rfl,fits_refl _⟩⟩⟩
  exact ⟨_,_,e.lo,e.row (Eventually.of_forall fun n => ⟨_,p n,fits_refl _⟩),
    (sub_add_cancel ..).symm⟩

lemma sensor (I : Integral v) (mem : m ∈ W.c.sensors) (hx : Interior m x)
    (hr : W.c.Holds (S.core x) m.read) (F : Frame S)
    (i : Band) (t) (ht : ∀ r ∈ Ioo i.a i.b, t ≤ m.tent x r) :
    W.profile x ((readWord S v m).cut F (F.slab i) (F.slab_cell i)) ≤ exp (-t) := by
  obtain ⟨z,w,a,b,sum⟩ := slice I hr F
  obtain ⟨r,l,tr,tl,rl⟩ := sensor_taps mem hx.size
  have dif : r - z = w - l := by
    rw [← sub_eq_iff_eq_add.mpr rl,sum]; abel
  have ev : W.Eval x (r-z) := by
    refine Eval.bridge ?_ (tr.eval.sub (a.steep.right a.tap.eval hx.2)) hx
    rw [dif]; exact (b.steep.left b.tap.eval hx.1).sub tl.eval
  have er : W.Eval x r := by simpa using ev.add a.tap.eval
  have el : W.Eval x l := by simpa [dif] using b.tap.eval.sub ev
  rw [profile, W.value_cut, value_read hr, rl, er.val_add el, map_add]
  refine (W.ultra x ..).trans (max_le ?_ ?_)
  · rw [← site_core F] at tr
    refine tr.lower_bound (F.slab_cell i) er t fun k hk => ?_
    rw [real_inner_smul_left,F.inner_H]
    cash [ht k.fst hk] unfold [Sensor.tent,rightH]
  · rw [← site_core F] at tl
    refine tl.lower_bound (F.slab_cell i) el t fun k hk => ?_
    rw [real_inner_smul_left,F.inner_H]
    cash [ht k.fst hk] unfold [Sensor.tent,leftH]

end World
end OAI.NumberTheory.RankCircuits.Virtual
