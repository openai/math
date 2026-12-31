module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Pair
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Guardian
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Honest
public import OAI.NumberTheory.Langlands.LatticeModifications.Economy

@[expose] public section
noncomputable section

/-!
# Synchronous playback

A watch synchronized between a stamp (active palette) and a marker
(total palette), preserving shells and flight room. No reader yet.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply

variable {I D : Type} {M : Machine I}

structure Ambo (M : Machine I) (D : Type) where
  watch : Watch M
  aux : I → Qty
  price : ℝ
  stamp : Stamp M
  pin : I → Marker
  pay : D → ℚ

namespace Ambo

structure Plays (j : Ambo M D) (X S : Station I) : Prop where
  agree : X.U = S.U
  normal : j.stamp.Normal X
  swell {x a u c} : Swell M X x a u j.stamp.mark c →
    Swell M S (j.watch.width x) (j.watch.box a) (u + j.aux) j.pin (c * j.price)
  early {B} : Allowed X.U X.K X.F B →
    X.Before B j.stamp.text → S.Before B (fun i => (j.pin i).word)
  apart {B x a u c} : Allowed X.U X.K X.F B →
    Swell M X x a u j.stamp.mark c →
    apartFrom X a.use B → apartFrom S (j.watch.box a).use B

abbrev full (t : Stamp M) (pay : D → ℚ) : Ambo M D :=
  ⟨.full,0,1,t,t.mark,pay⟩

abbrev pair (t : Stamp M) (d : Bool) (y : Qty) (b : Batch M.N) (v : I → Qty)
    (c : ℝ) (m : I → Marker) (pay : D → ℚ) : Ambo M D :=
  ⟨.pair d y b,v,c,t,m,pay⟩

variable {X Y S : Station I} {t : Stamp M} (pay : D → ℚ)

lemma full_plays (h : t.Normal S) : (full t pay).Plays S S where
  agree := rfl
  normal := h
  swell k := by simpa [full, Watch.width, Watch.box]
  early _ := id
  apart _ _ := id

lemma pair_plays {g : X.Fork Y S} (h : t.Normal X)
    {y b v n c m} (k : Swell M Y y b v n c) (sync : g.Sync t.mark n m) (d) :
    (pair t d y b v c m pay).Plays X S where
  agree := g.U
  normal := h
  swell {x a u _} l := by
    have q := l.twin k sync d
    have e : Cuisine.twin d v u = u+v := by cases d <;> simp [Cuisine.twin,add_comm]
    rw [e] at q
    exact q
  early := sync.before_left
  apart allowed l z := by
    have u := (g.clear l.marked.toClear).clean
    have v := (g.symm.clear k.marked.toClear).clean
    have db := g.apart allowed k.marked.allowed
    cases d
    · filter_upwards [v.use_mul u, db,g.lift z] with i sub e z
      exact (Finset.disjoint_union_left.mpr ⟨e.symm,z⟩).mono_left sub
    · filter_upwards [u.use_mul v, db,g.lift z] with i sub e z
      exact (Finset.disjoint_union_left.mpr ⟨z,e.symm⟩).mono_left sub

end Ambo

lemma Watch.width_add (j : Watch M) (x y : Qty) :
    j.width (x+y) = j.width x + y := by
  rcases j with _ | ⟨_|_,_,_⟩
  · rfl
  · exact (add_assoc ..).symm
  · exact add_right_comm ..

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

/-!
# Through earnings

A synchronous wage reader. Conditions suffice to reduce all sailing
requirements to climbing. Pulse and credit deliveries can be supplied
by matching a unary guardian.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open Supply PIT Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]

namespace Ambo

section

variable {U : UFrame I} {p : Lamps M}
variable (j : Ambo M D) (e : Edict M D ι) (w : Wage U p Z)

abbrev face :=
  j.watch.face w.pose e.head j.pay

abbrev credit (q : Sheet M.N D) :=
  w.cut (j.watch.width q.tag.width) (j.pay q.tag.yaw) (j.watch.box q.box)

abbrev Visible (x : Context M D) (q : Sheet M.N D) :=
  PierPoint e x q ∧ x.stamp = j.stamp ∧ (j.face e w).Live (x.sheet * q).tag

end

section

variable {U : UFrame I} (j : Ambo M D) (e : Edict M D ι)
    (o : Office M D) (w : Wage U o.lamp Z)

/-- Delivery requirements in readable contexts: credit passage along
traffic arrows and meal preservation on pulses. -/
structure Air : Prop where
  tip {x q r k f} :
    j.Visible e w x q → j.Visible e w x r → e.program.Go k q r f →
    let cost := (j.watch.turn U o.toViewer (f.wl x.sheet.box)).push (j.credit w (x.sheet*q))
    cost ≤ j.credit w (x.sheet*r) ∧ (k = true → cost ≤ ⊥)
  pulse {x} (c : Convoy M D 1) :
    e.loom.Candidate c → e.head.lab c.fee = 0 →
    (∀ v, j.Visible e w x (c.board.obj v)) →
    (j.watch.turn U o.toViewer ((c.board.map (bot_le (a := ⊤))).wl x.sheet.box)).IsIso

abbrev dues : Passage M D :=
  w.receipts o.toViewer j.watch j.pay

abbrev read (z : Z) :=
  w.reader o.toViewer z j.watch j.pay

abbrev honest :=
  w.Honest o.toViewer j.watch j.pay e j.stamp

end

/-- Set-up. -/
structure Airs (j : Ambo M D) (s : Station I) (e : Edict M D ι) (o : Office M D)
    (w : Wage s.U o.lamp Z) : Prop where
  plays : j.Plays e.st s
  guardian : Guardian e o
  air : j.Air e o w
  seats : w.Seats s
  even : w.Even s

variable {j : Ambo M D} {s : Station I} {e : Edict M D ι} {o : Office M D}
  {w : Wage s.U o.lamp Z} {x : Context M D} {q : Sheet M.N D}

omit [GeneralizedBooleanAlgebra Z] in
lemma litAt (u : j.Visible e w x q) :
    j.stamp.LitAt e.st (j.face e w) (x.sheet*q) := by
  have a := u.1
  refine ⟨?_,u.2.2⟩
  rw [← u.2.1]
  exact a.ok.marked_mul a.packet.toParcel a.use

namespace Airs
variable (h : j.Airs s e o w)
include h

lemma dynamic (a : j.stamp.LitAt e.st (j.face e w) q)
    {c} (p : HasMass e.st j.stamp.mark q.box c) :
    Swell M e.st q.tag.width q.box q.tag.year j.stamp.mark c :=
  ⟨a.1.resetYaw (), (h.guardian.key.basic.heading.bright a.2.1).1,p⟩

lemma swell (a : j.stamp.LitAt e.st (j.face e w) q) :
    ∃ d, Swell M s (j.watch.width q.tag.width) (j.watch.box q.box)
      (q.tag.year+j.aux) j.pin d :=
  ⟨_,h.plays.swell (h.dynamic a a.1.hasMass.choose_spec)⟩

lemma full (a : j.stamp.LitAt e.st (j.face e w) q) :
    w.Full (j.watch.width q.tag.width) (j.watch.box q.box) :=
  h.seats.full a.2.2 (h.swell a).choose_spec

lemma fits (a : j.stamp.LitAt e.st (j.face e w) q) :
    (plank s.U o.lamp).ok (glow o.lamp (j.watch.box q.box)) :=
  h.seats.fits (h.swell a).choose_spec

end Airs
end Ambo
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
