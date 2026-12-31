module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor.Sap
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor.Stem
public import OAI.NumberTheory.Langlands.LatticeModifications.Paying

/-!
# Flowering

Producing the sap for a stem on arbitrary tests of the finite-level
atlas from eventual tethering estimates on a fixed full-level cable.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor
open AG Space _root_.CategoryTheory Cable canopy
open scoped TensorProduct

variable {R : Roster} {S : Shape R} {X : Space R.k} {G : GD X}
  {l : ℕ} (hl : 1 ≤ (l:ℕ∞)) {f : X ⟶ S.atlas l} (F : G.Map (S.gd l) f)

/-- Reading from finite level down to level one commutes with the
canopy. (Use the forget-map calculation as in `Darning.Needle`.) -/
lemma square :
    ((highMap F).trans S.receiptMap).arr =
      ((downMap F).trans (F.trans (S.forgetMap hl))).arr := by
  let h : (l:ℕ∞) ≤ ⊤ := le_top
  have eq : ((S.forgetMap h).trans (S.forgetMap hl)).arr = S.receiptMap.arr := by
    ext A a : 2
    exact Reframe.Arrow.ext (S.forget_forget ..) (Actor.lower_lower ..)
  change (highMap F).arr ≫ S.receiptMap.arr = _
  rw [← eq]
  ext A a : 2
  exact congrArg (S.forgetMap hl).arr.app a.property.symm

lemma pullQ_eq {Y : Space R.k} {H : GD Y} {g g' : X ⟶ Y}
    {J : G.Map H g} {J' : G.Map H g'} (h : J.arr = J'.arr) :
    EPic.pullQ J = EPic.pullQ J' := by
  have e : g = g' := by
    ext A x : 2
    rw [← G.src_id x, ← J.src, ← J'.src, h]
  subst g'
  cases J; cases J'
  cases h; rfl

structure Bud (hl : 1 ≤ (l:ℕ∞)) (F : G.Map (S.gd l) f) (t : Stem S)
    extends Sap F t.n t.E where
  socket : z.socket = t.lead.socket.pull (highMap F)
  bill : z.bill = EPic.pullQ ((downMap F).trans (F.trans (S.forgetMap hl))) t.tag

variable {hl F} {t : Stem S}

lemma Bud.ink (d : Bud hl F t) (e) :
    GhostSystem.Lat.Ink (d.z.socket.system e)
      (((t.lead.coin e).pull (F.trans (S.forgetMap hl))).pull (downMap F)) := by
  rw [d.socket]
  intro A _ a
  obtain ⟨w,hw,h⟩ := t.lead.ink e A ((highMap F).arr.app a)
  change _ = (t.lead.coin e).mat (((highMap F).trans S.receiptMap).arr.app a) at h
  rw [square hl] at h
  exact ⟨w,hw,h⟩

def Stem.Flowers (t : Stem S) (hl : 1 ≤ (l:ℕ∞)) : Prop :=
  ∀ {X : Space R.k} {G : GD X} {f : X ⟶ S.atlas l} (F : G.Map (S.gd l) f)
    [PerfectLocal R.p (canopy f)] [PerfectLocal R.p (canopyGd F).arr],
    Nonempty (Bud hl F t)

lemma fast (R : Roster) {E : Type} [Finite E] (σ : Equiv.Perm E) (u : ℕ) :
    ∃ D : ℕ, D ≠ 0 ∧ σ^D = 1 ∧ 2*(D*u+4)+1 < R.p^D := by
  let m := orderOf σ * (4*u+10)
  have hm : 4*u+10 ≤ m := Nat.le_mul_of_pos_left _ (orderOf_pos σ)
  refine ⟨m+m, by omega, ?_, ?_⟩
  · rw [pow_add]
    unfold m
    rw [pow_mul,pow_orderOf_eq_one,one_pow,one_mul]
  · rw [pow_add]
    have hp := (Fact.out : R.p.Prime).one_lt
    have v : m ≤ R.p^m := (Nat.lt_pow_self hp).le
    exact lt_of_lt_of_le (by nlinarith : 2*((m+m)*u+4)+1 < m*m) (Nat.mul_le_mul v v)

open Filter
variable [PerfectLocal R.p (S.atlas ⊤)] [PerfectLocal R.p (S.gd ⊤).arr]
  [RelPicAPI R.p R.k] [BackAPI R.p R.k]

lemma eventual_flowers {σ : Equiv.Perm t.E} {u : ℕ}
    (z : Cable R.p (S.gd ⊤) t.n t.E σ 1)
    (hs : z.socket = t.lead.socket)
    (hz : z.Narrow u) (hb : z.bill = EPic.pullQ S.receiptMap t.tag)
    (ht : ∀ {A : CommAlgCat.{0} R.k} [PerfectRing A R.p] (l D : ℕ)
      (x y : S.atlas ⊤ A), (S.forget (le_top : (l:ℕ∞) ≤ ⊤)).app x = (S.forget le_top).app y →
        Gauge.Tether l (D*u : ℕ) ((z.roll D).T x) ((z.roll D).T y)) :
    ∀ᶠ l : ℕ in atTop, ∀ hl : 1 ≤ (l:ℕ∞), t.Flowers hl := by
  obtain ⟨D,hD,hσ,large⟩ := fast R σ u
  filter_upwards [eventually_ge_atTop (2*(D*u)+2)] with l level hl X G f F _ _
  refine ⟨{
    D := D
    σ := _
    fix := fun e => by rw [hσ]; rfl
    z := (z.roll D).pull (highMap F)
    b := _
    w := _
    large := large
    room := le_rfl
    level := level
    bound := fun x y h => ht l D _ _
      (x.property.symm.trans ((congrArg f.app h).trans y.property))
    socket := by rw [← hs]; rfl
    bill := ?_
  }⟩
  rw [bill_pull (narrow_roll z hz D), bill_roll hz hD, hb, ← EPic.pullQ_comp,
    pullQ_eq (square hl F)]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor
