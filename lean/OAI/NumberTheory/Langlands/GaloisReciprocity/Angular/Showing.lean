module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Tri
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Bridge
import OAI.Analysis.Langlands.Growth.Tropical
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PixelCrop

/-!
# Full pad synthesis

Triples paid, and producing gates via meeting conditions. The tower lens
bridge is used to compare two programs in the triangles of the Pad lemma.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
  {f : Frame c K} {s : Side} {b : Band}


variable {A Y : Alphabet} {R : ℝ}

namespace Tri
variable (x : Tri f s b S A)

structure Paid (R D : ℝ) (u : Coupon (F.slot (f.X s b))) : Prop where
  fire (j) : Tail (x.fire j) D
  q : Warm s R D (spin (f.pix s b) x.q u)
  t : Tail x.t D
  small : dist u 0 ≤ R⁻¹

namespace Paid
variable {x} {u : Coupon (F.slot (f.X s b))}

lemma mono {D E} (hx : x.Paid R D u) (h : D ≤ E) : x.Paid R E u where
  fire j := (hx.fire j).mono h
  q := hx.q.mono h
  t := hx.t.mono h
  small := hx.small

lemma twist (h : Setup F C f) {D} (hx : x.Paid R D u)
    {y : f.Fire s S (A.prod Y)} (hy : ∀ j, Tail (y j) D) :
    (x.twist y).Paid R D u where
  fire := hy
  q := by
    have hr := hx.q.run (.left _ Y)
    rw [run_spin _ _ _ h.slot] at hr
    exact hr
  t := (Tail.run_iff ..).mpr hx.t
  small := hx.small

lemma base (h : Setup F C f) (hx : x.Paid R (c.M^300) u)
    {d : S.Flag Y} (hd : Tail d (c.M^300)) :
    (x.base d).Paid R (c.M^400) u := by
  apply twist h (hx.mono (by tropical [h.big.start]))
  intro j
  exact (Tail.add ((Tail.run_iff (.left _ _)).mpr (hx.fire j))
    ((Tail.run_iff (.right _ _)).mpr hd)).mono (by tropical [h.big.start])

end Paid

def showOn (p : Pool F C f s b) (u : Coupon (F.slot p.X)) : p.Scene A := fun e =>
  x.showAt p.h e.2.1 ((p.blaze e).comp (F.reduce _)) ((p.blaze e).flag u)

/-- Reassociate operands after specialization (before the comparison). -/
lemma showOn_eq (p : Pool F C f s b) (u) :
    x.showOn p u =
      p.seeL ((F.reduce _).flag (p.h.echo x.fire)) +
        p.seeL (spin (f.pix s b) x.q u) + p.seeL ((F.slot _).play x.t) := by
  funext e
  simp only [showOn, showAt, Beam.flag_comp, Pi.add_apply, Pool.seeL, Beam.flag_play,
    Pool.blaze_eq, proj_spin _ _ _ p.h.slot, flag_reel]

variable {x} {u : Coupon (F.slot (f.X s b))}

lemma Paid.showing (v : Venue F C f b) (hr : Radius c R) (hx : x.Paid R (c.M^400) u) :
    Warm s R (c.M^500) (x.pad v.toSetup u) ∧
    ∀ p : Pool F C f s b,
      p.gap (p.seeL (x.pad p.h u)) (x.showOn p u) ≤ c.z (-7000) := by
  have hf := Warm.echo v hr hx.fire (by tropical [v.big.start])
  have ht := Warm.play (s := s) v hr hx.t (by tropical [v.big.start])
  have hs := hf.add v hr hx.q
  refine ⟨(hs.add v hr ht).mono (by tropical [v.big.start]), fun p => ?_⟩
  rw [showOn_eq, pad]
  have h₁ := p.defect_wisp
    (hs.ticket_wisp v hr (by tropical [v.big.start]))
    (ht.ticket_wisp v hr (by tropical [v.big.start]))
  have h₂ := p.defect_wisp
    (hf.ticket_wisp v hr (by tropical [v.big.start]))
    (hx.q.ticket_wisp v hr (by tropical [v.big.start]))
  refine (p.gap_triangle ..).trans ((add_le_add h₁ (p.gap_add ..)).trans ?_)
  rw [p.gap_self, add_zero]
  tropical unfold [Tempo.z] [h₂,v.big.stock]

lemma Paid.ticket (v : Venue F C f b) (hr : Radius c R) (hx : x.Paid R (c.M^400) u) :
    Ticket s R 1 (x.pad v.toSetup 0) :=
  Ticket.of_warm v hr (hx.showing v hr).1 ((x.dist_wind ..).trans hx.small)

end Tri

/-- Contact condition for pixels with the tower. -/
def Contact {s : Side} {b : Band} (f : Frame c K) (i : f.Pane s b) (j : (f.headPix s).pane) :
    Prop :=
  ∃ q : Nat.Primes, K.good q ∧ ∃ x y,
    ((f.pix s b).shape i).thick x ≠ 0 ∧ ((f.headPix s).shape j).thick y ≠ 0 ∧
    Joins K (shot s q) x y

lemma Pool.contact (p : Pool F C f s b) (e : p.Edge) (he : 0 < p.edgeWt e) :
    Contact f e.2.1 e.2.2 :=
  ⟨e.1.val, (p.spray.valid e.1).1, p.witness he⟩

namespace Tri

variable (x : Tri f s b S A)
variable (d : S.Flag Y) (k : f.Pane s b → Equiv.Perm (A.prod Y))

/-- Mechanism for reaching the gate k, before rotation. y is the actual
table to activate on the extended alphabet. Gates are supplied also in
the tower; the conditions ask for contact motion from fuel to tower and
from tower to work. -/
structure Reaches (y : f.Fire s S (A.prod Y))
    (g : (f.headPix s).pane → Equiv.Perm (A.prod Y)) : Prop where
  bound (j) : Tail (y j) (c.M^400)
  activates (i j) (hc : Contact f i j) :
    mist (rename (g j) (stack (x.fire i) d)) (y i) ≤ c.z (-100000000)
  pass (i j) (hc : Contact f i j) : x.Pass d i (k i) (g j)

variable {x d k} {y : f.Fire s S (A.prod Y)} {g}
    {u : Coupon (F.slot (f.X s b))}

lemma Reaches.moves (v : Venue F C f b) (hh : x.Reaches d k y g)
    (hb : (x.base d).Paid R (c.M^400) u) (p : Pool F C f s b) :
    p.gap
      (fun e => rename (k e.2.1) ((x.base d).showOn p u e))
      ((x.twist y).showOn p u) ≤ c.z (-7000) := by
  let q := v.pool (v.big.half_fuel s)
  have ht : q.Ties (x.base d).fire y g :=
    fun e he => hh.activates _ _ (q.contact e he)
  have he : c.M^400 ≤ c.M^500 := by tropical [v.big.start]
  let e₁ := p.west (p.h.echo (x.base d).fire)
  let e₂ := p.west (p.h.echo y)
  have hbri : p.gap (fun e => rename (g e.2.2) (e₁ e)) e₂ ≤ c.z (-9000) :=
    ht.bridge (fun j => (hb.fire j).mono he) (fun j => (hh.bound j).mono he) p v.fits
  unfold Pool.gap
  have hnn : 0 ≤ 2 * c.z (-100000000) := by tropical [c.z_pos (-100000000)]
  apply le_trans _
    ((add_le_add hbri (p.avg_const hnn)).trans (by tropical unfold [Tempo.z] [v.big.stock]))
  rw [Pool.gap, ← Pool.avg_add]
  apply p.avg_mono
  intro e he
  have cmp := (hh.pass _ _ (p.contact e he)).local_gap p.h y
    ((p.blaze e).comp (F.reduce _)) ((p.blaze e).flag u)
  rw [Beam.flag_comp, Beam.flag_comp] at cmp
  exact cmp

lemma Reaches.swing (v : Venue F C f b) (hr : Radius c R)
    (hh : x.Reaches d k y g)
    (hb : (x.base d).Paid R (c.M^400) u)
    (ht : (x.twist y).Paid R (c.M^400) u) :
    mist ((x.twist y).pad v.toSetup u)
      ((f.pix s b).rotate k ((x.base d).pad v.toSetup u)) ≤ c.z (-3000) := by
  let p := v.pool (v.big.half_work s v.fits)
  obtain ⟨wb,gb⟩ := hb.showing v hr
  obtain ⟨wt,gt⟩ := ht.showing v hr
  rw [mist_comm]
  apply p.descend_wisp (((wb.wisp v hr).rotate v k).mono
    (by tropical unfold [Tempo.z] [v.big.stock])) (wt.ticket_wisp v hr le_rfl)
  rw [p.seeL_rotate]
  apply (p.gap_triangle4 _
    (fun e => rename (k e.2.1) ((x.base d).showOn p u e))
    ((x.twist y).showOn p u) _).trans
  rw [p.gap_rename, p.gap_comm ((x.twist y).showOn p u)]
  tropical unfold [Tempo.z] [gb p,gt p,hh.moves v hb p,v.big.stock]

variable (x d)

/-- Gate after any final rotation. -/
def output (h : Setup F C f) (lit : f.Pane s b → Equiv.Perm (A.prod Y)) :=
  (f.pix s b).rotate lit ((F.slot _).adjoin (x.pad h 0) d)

/-- Asset for producing the target gate after rotation. -/
def Produces {p : c.Plan} (w : f.Paint p)
    (lit : f.Pane s b → Equiv.Perm (A.prod Y)) : Prop :=
  ∃ k y g, x.Reaches d k y g ∧
    ∃ rot : (Vec c.r → Vec c.r) → Equiv.Perm (A.prod Y),
      ∀ i U, Rotates p.n U (w.model s b i) (f.v s b i) →
        x.Shield d i ((rot U).trans (k i)) (lit i)

variable {x d}

lemma Produces.ticket {p : c.Plan} {w : f.Paint p}
    (v : Venue F C f b) (hr : Radius c R) (hw : w.Good F C)
    {lit} (hp : x.Produces d w lit) (hd : Tail d (c.M^300))
    (hx : x.Paid R (c.M^300) u) :
    Ticket s R 1 (x.output d v.toSetup lit) := by
  obtain ⟨k,y,g,h,rot,rot_ok⟩ := hp
  have hb := hx.base v.toSetup hd
  have ht := (hx.mono (by tropical [v.big.start])).twist v.toSetup h.bound
  apply Ticket.of_leaf v hr (hw.leaf _ _ v.fits) (ht.showing v hr).1
    ⟨_,lit,(hb.showing v hr).1,rfl⟩ _ (h.swing v hr hb ht) rot
  · intro i U hr a ha q
    dsimp [q]
    rw [flag_rename, mask _ _ i ha, mask _ _ i ha, ← rename_trans]
    apply ((rot_ok i U hr).local_gap _
      (q.comp (F.reduce _)) _).trans
    tropical unfold [Tempo.z] [v.big.stock]
  · rw [output, ← base_pad, Pixel.dist_rotate _ v.slot]
    exact (dist_wind ..).trans hx.small

end Tri
end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
