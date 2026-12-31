module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual.Ice
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Roll
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Signed shelf for tall lamps

Cap the signed shelf using each fee's chosen height. For any receipt,
its pull is equivalent in raw billing to the ordinary shelf. Two steps:

* The capped shelf is receipt-independent, because capped
  defect is killed by the height and the uncapped one is scarce to
  that precision.
* For a fixed receipt f, f-pull of the capped shelf costs nothing more
  than ordinary plus (scalar) cap plus error from pond reflection.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual

open PIT Supply Pond Fire Filter
open scoped Ac

variable {I σ H : Type} [AddCommGroup H] {M : Machine I} {p : Lamps M}
  {s : Station I} {O : Orchard σ} {q : Annual s p O H}
variable {m : I → Marker}

variable {X Y : Battery M}

theorem incl_raw {U V : Cut p X} :
    q.Incl m U V ↔ q.raw m U V = 0 :=
  (q.cash m).pays_iff

def frost (p : Lamps M) (n : I → ℕ) (X : Battery M) : Cut p X :=
  fun i => cap (p i) (n i) _

variable {n : I → ℕ}

/-- Capping rounds a scarce defect off entirely. -/
theorem raw_ice {U V : Cut p X} (v : q.Ready)
    (e : Scarce s p n m (fun i => (U i).defect (V i))) :
    q.raw m (U ⊔ frost p n X) (V ⊔ frost p n X) = 0 := by
  refine raw_join ?_ (q.raw_zero m (Eventually.of_forall fun _ => le_sup_right))
  refine le_antisymm ?_ (q.raw_pos ..)
  rw [← bill_zero v e]
  exact (q.cash m).exch_le <| Eventually.of_forall fun _ =>
    Pond.round _ _ (le_trans inf_le_right le_sup_left) le_sup_right

theorem touch_ice {f : Arrow p X Y} {U : Cut p X} (v : q.Ready)
    (k : Scarce s p n m (fun i => (f i).ker.obj))
    (c : Scarce s p n m (fun i => (f i).range.quot))
    (a : q.Incl m (frost p n X) U) :
    q.Touch m (pre f (send f U ⊔ frost p n Y)) U := by
  have h : pre f (send f U ⊔ frost p n Y) = U ⊔ pre f (frost p n Y) :=
    funext fun _ => Mor.pull_sup_push ..
  rw [h]
  refine ⟨raw_join (q.raw_zero m (Eventually.of_forall fun _ => le_rfl))
    (raw_trans ?_ (incl_raw.mp a)), q.raw_zero _ (Eventually.of_forall fun _ => le_sup_left)⟩
  refine le_antisymm ?_ (q.raw_pos ..)
  apply le_trans _ (le_of_eq ((congrArg₂ (· + ·) (bill_zero v k) (bill_zero v c)).trans
    (add_zero 0)))
  rw [← Cash.exch_add]
  exact (q.cash m).exch_le (Eventually.of_forall fun _ => Pond.reflect ..)

abbrev roots (r : ∀ i, Slip M i) : I → Tokens := fun i => (r i).root

variable (q)

def lift (A) (r : ∀ i, Slip M i) : Arrow p (q.wire (roots r)) (q.wire A) :=
  fun i => (p i).eye.map ((r i).map (A i))

def height (h : H) (a : O.Fee) : I → ℕ := by
  classical
  exact if e : ∃ n, q.Hat h a n then e.choose else 0

def floe (h : H) (A) (a : O.Fee) (r) :=
  send (q.lift A r) (q.shelf h (roots r) a) ⊔ frost p (q.height h a) (q.wire A)

/-- Signed shelf. -/
def polar (h : H) (A) (a : O.Fee) : Cut p (q.wire A) := by
  classical
  exact if e : ∃ r : ∀ i, Slip M i, Auth s A r then q.floe h A a e.choose else ⊤

structure Rink : Prop extends q.Ready where
  capped : q.Capped
  lax : Lax s

variable {q} {h : H} {A : I → Tokens} {r : ∀ i, Slip M i} {a : O.Fee}

namespace Signed
variable (z : q.Signed h A m r)
include z

theorem replace {t : ∀ i, Slip M i} (u : Auth s A t) :
    q.Signed h A m t := ⟨z.ok,z.mark,z.spare,u⟩

theorem root_sub : ∀ᶠ i in s.U.f, roots r i ⊆ A i :=
  z.receipt.mono fun _ h => h.principal.subset

theorem width : (fun i => (A i).width) =ᶠ[s.U.f] (fun i => (roots r i).width) :=
  z.receipt.mono fun _ h => h.principal.width.symm

theorem shape : q.z h (roots r) = q.z h A := by
  obtain ⟨_,e⟩ := z.mark
  rw [Annual.z, ((Station.attained_near e.width).congr z.width).temper_eq]
  rfl

theorem post (l : Lax s) : q.Post h (roots r) m := by
  obtain ⟨w,e⟩ := z.mark
  refine ⟨⟨z.ok.1, z.shape.symm ▸ z.ok.2⟩, w, ⟨e.white, e.width.congr_width z.width,
    e.allowed.mono z.root_sub,?_,e.gate, l _ _ z.root_sub e.trim⟩,
    z.receipt.mono fun _ h => h.principal.plain⟩
  filter_upwards [e.marked,z.receipt] with i k r using
    ⟨principal_marked r.principal k.1,k.2⟩

theorem dense : Dense s m (q.lift A r) := by
  obtain ⟨w,e⟩ := z.mark
  exact fun _ l => (l _ _ _ e z.spare r z.receipt).2

variable (v : q.Rink)
include v

theorem hat (ha : O.Valid a) : q.Hat h a (q.height h a) := by
  have f := v.capped _ _ z.ok.1 ha
  rw [height,dite_eq_left f]; exact f.choose_spec

theorem tall (ha : O.Valid a) : Tall s (q.polar h A a) := by
  have e : ∃ r : ∀ i, Slip M i, Auth s A r := ⟨_,z.receipt⟩
  rw [polar,dite_eq_left e]
  exact ⟨_,(z.hat v ha).light,Eventually.of_forall fun _ => le_sup_right⟩

theorem capped (ha : O.Valid a) : q.Touch m (q.polar h A a) (q.floe h A a r) := by
  have e : ∃ r : ∀ i, Slip M i, Auth s A r := ⟨_,z.receipt⟩
  obtain ⟨_,t⟩ := z.mark
  have u := (z.hat v ha).receipts _ _ _ t z.spare z.ok
  rw [polar,dite_eq_left e]
  exact ⟨raw_ice v.toReady (u _ _ e.choose_spec z.receipt),
    raw_ice v.toReady (u _ _ z.receipt e.choose_spec)⟩

theorem pull (ha : O.Valid a) :
    q.Touch m (pre (q.lift A r) (q.polar h A a)) (q.shelf h (roots r) a) := by
  refine ((z.capped v ha).pull _).trans ?_
  have t := z.hat v ha
  obtain ⟨_,e⟩ := z.mark
  obtain ⟨x,y⟩ := t.light _ _ _ e z.spare r z.receipt
  exact touch_ice v.toReady x y (t.deep _ _ (z.post v.lax) (z.spare.mono z.root_sub))

theorem loss {b} (ha : O.Valid a) (hb : O.Valid b) :
    (q.cash m).exch (loss q.shop (O.native.yard ⊤ ⊤) (q.polar h A) a b) =
      (q.cash m).exch (loss q.shop (O.native.yard ⊤ ⊤) (q.shelf h (roots r)) a b) :=
  (z.dense.price v.toReady (z.tall v hb)).trans ((z.pull v ha).price (z.pull v hb))

theorem shelved :
    Shelved q.shop (O.native.yard ⊤ ⊤) (q.cash m) (q.z h A) (q.polar h A) := by
  have p := (v.stock _ _ _ (z.post v.lax)).shelf
  rw [z.shape] at p
  refine ⟨?_,?_,?_,?_⟩
  · intro a b ha hb le
    rw [Cash.pays_iff,z.loss v hb.valid ha.valid,← Cash.pays_iff]
    exact p.anti _ _ ha hb le
  · intro n hn a b ha hb cover
    have h := Touch.inf Finset.univ _ _ (fun j => z.pull v (ha j).valid)
    rw [Cash.pays_iff]
    exact ((z.dense.price v.toReady (z.tall v hb.valid)).trans (h.price (z.pull v hb.valid))).trans
      ((q.cash m).pays_iff.mp (p.cover hn _ _ ha hb cover))
  · intro a w hw t
    rw [Cash.pays_iff,z.loss v t.tick.valid t.tick'.valid,← Cash.pays_iff]
    exact p.strip _ _ hw t

  · intro a W F d hW room t ε hε
    filter_upwards [p.tail a W F d hW room t ε hε] with n u k hk
    obtain ⟨e,u⟩ := u k hk
    refine ⟨e,?_⟩
    have dn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
    have dh := div_pos hW dn
    have g : (k : ℝ) * (W/n) + W/n ≤ W := by
      rw [← add_one_mul,← mul_div_assoc,div_le_iff₀ dn,mul_comm W]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hW.le
    have ha := room _ _ (mul_nonneg (Nat.cast_nonneg k) dh.le) dh g
    rw [Cash.max_iff,z.loss v ha.tick.valid e.valid,← Cash.max_iff]
    exact u

end Signed
end OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual
