module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Audible
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.KeystoneLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.TesterTheorem
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Flight.Valid.Arm
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Watch.Cable
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Land
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Loads
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Compare
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Launch
import OAI.NumberTheory.Langlands.LatticeModifications.DykeSpring

@[expose] public section
noncomputable section

/-!
# Casting

Through this synchronized ambo, the local flight is a pivot iff
all placements from these contexts pass the wage test.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ambo

open PIT Supply Cube Filter

variable {I D ι : Type} {M : Machine I} {n : ℕ} [AddCommGroup D]
variable [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]

section

variable (j : Ambo M D) (s : Station I) (e : Edict M D ι)

/-- Placement card. Here `u` the width; fee `g`; yaw movement `d`. -/
structure Card (φ : Flight M n) (u : Qty) (g : ℚ) (d : D) : Prop where
  valid : φ.Valid e.st u
  joint : φ.Valid s u
  arm : (φ.launch u d).Local e
  step b : j.pay (b+d) = j.pay b + g

variable (o : Office M D) (w : Wage s.U o.lamp Z)

/-- All-mask read. -/
def Exact {k} (B : Board M D k) :=
  ∀ z, (j.read o w z).Exact B

/-- All-mask pivot. -/
def Pivot (l : Launch M D) :=
  ∀ z, Voyage.Pivot e (j.face e w) j.stamp (j.read o w z) l

end

variable {j : Ambo M D} {s : Station I} {e : Edict M D ι} {o : Office M D}
variable {w : Wage s.U o.lamp Z} {φ : Flight M n} {u : Qty} {g : ℚ} {d : D}

omit [Serre.Available] in
lemma Card.steps (c : j.Card s e φ u g d) (b : D) (k : ℕ) :
    j.pay (b + k • d) = j.pay b + k • g := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul,← add_assoc,c.step,ih,succ_nsmul,add_assoc]

namespace Airs

variable [s.U.CI] (h : j.Airs s e o w) (c : j.Card s e φ u g d)
include h c

lemma cast {x : Context M D} (st : x.stamp = j.stamp) (ok : x.OK e.st)
    (use : x.Use e.st (φ.launch u d).all)
    (live : (((φ.launch u d).board).wl x.sheet).Live (j.face e w)) :
    let y := j.watch.width x.sheet.tag.width
    let b := j.pay x.sheet.tag.yaw
    let a := j.watch.box x.sheet.box
    w.pose y b ∧
    Wage.Placed s φ j.pin y (rank M e.st.U x.pre.box * j.price) a ∧
    (w.Works s o.toViewer u g φ y b a ↔
      j.Exact s o w ((φ.launch u d).board.wl x.sheet)) := by
  have l : (j.face e w).Live x.sheet.tag := by
    have k : (j.face e w).Live (x.sheet.tag + level (⊥ : Vtx n) • fare I u d) := live ⊥
    have z : level (⊥ : Vtx n) = 0 := by simp [level]
    rwa [z,zero_smul,add_zero] at k

  have marked := ok.marked
  have mass := ok.hasMass
  have use' := use.mono (c.valid.launch_all d).symm.le
  have be := use'.2
  rw [st] at marked mass be
  have A := h.dynamic ⟨marked,l⟩ mass
  have S := h.plays.swell A
  have allowed := c.valid.setup.usage.toAllowed
  have be := h.plays.early allowed be
  have apart := h.plays.apart allowed A (harbor ok use')
  refine ⟨l.2,⟨⟨_,S⟩,apart,be⟩,?_⟩
  let L := φ.launch u d
  have runs := Upper.launch_runs h.guardian.key.basic c.arm
  have v (i : Vtx n) : j.Visible e w x (L.board.obj i) :=
    ⟨⟨ok,use.mono (.of_forall (Upper.use_all L i)),runs.ok i,(live i).1⟩,st,live i⟩
  let Y (i : Vtx n) := j.watch.width (x.sheet.tag.width + level i • u)
  let b (i : Vtx n) := j.pay (x.sheet.tag.yaw + level i • d)
  have view :
      w.Honors (j.watch.view φ o.toViewer x.sheet.box) Y b ↔
        j.Exact s o w (L.board.wl x.sheet) :=
    ⟨fun test => test.clears,
     fun q => ⟨fun _ _ e => (h.go (v _) (v _) (runs.go e.le)).1.paid,q⟩⟩
  have ym : Y = fun i => j.watch.width x.sheet.tag.width + level i • u :=
    funext fun _ => j.watch.width_add ..
  have bm : b = fun i => j.pay x.sheet.tag.yaw + level i • g :=
    funext fun _ => c.steps ..
  unfold Wage.Works
  rw [← ym, ← bm]

  refine Iff.trans ?_ view
  refine h.seats.honors_compare (fun i => (live i).2) (fun i => ?_)
    (.of_forall (j.watch.compare _ _ _))
  have k := c.joint.floats S apart be i
  unfold rates at k
  rw [← congrFun ym i] at k
  obtain ⟨_,r⟩ := h.swell (litAt (v i))
  exact ⟨_,_,_,_,_,_,k,r,.of_forall fun _ => add_right_comm ..⟩

lemma pivot (pay : w.License s o.toViewer u g φ j.pin) :
    j.Pivot s e o w (φ.launch u d) := by
  intro z x st ok use live
  obtain ⟨pose,pl,t⟩ := h.cast c st ok use live
  exact t.mp (pay _ _ pose _ _ pl) z

end Airs

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ambo


/-!
# Return from sailing to a test

Returning a single dynamic-stamp test at a dynamic pose, given that we can
read, and we can place the launch into this edition of the edict.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ambo

open PIT Supply Cube

variable {I D ι : Type} {M : Machine I} {n : ℕ} [AddCommGroup D]
variable [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]

def Clears (j : Ambo M D) (e : Edict M D ι)
    {U : UFrame I} {p : Lamps M} (w : Wage U p Z) (u : Qty) (d : D) :=
  ∀ c, (j.face e w).Live c → ∀ k : ℕ, (j.face e w).Live (c + k • fare I u d)

namespace Airs

variable [KeystoneLaw] [Upper.Theorem]
variable {j : Ambo M D} {s : Station I} {e : Edict M D ι} {o : Office M D}
variable {w : Wage s.U o.lamp Z} {φ : Flight M n} {u : Qty} {g : ℚ} {d : D}

lemma rebound [s.U.CI] (h : j.Airs s e o w)
    (q : j.honest e o w)
    (c : j.Card s e φ u g d)
    (clear : j.Clears e w u d)
    (final : j.stamp.Final e.st)
    {y b r} (start : (j.face e w).live y b) (pos : 0 ≤ r) :

    ∃ a, Wage.Placed s φ j.pin (j.watch.width y) (r * j.price) a ∧
      w.Works s o.toViewer u g φ (j.watch.width y) (j.pay b) a := by
  have u₀ := c.arm.usage
  have basic := h.guardian.key.basic
  obtain ⟨x,st,k,f,rfl,t,v⟩ := land basic.stock basic.exterior_roles final.1
    u₀.spare.roleSpare (final.2 _ u₀.toAllowed u₀.spare)
    (basic.heading.bright start.1).1.supports b pos
  have live : ((φ.launch u d).board.wl x.sheet).Live (j.face e w) :=
    fun _ => clear _ (f.symm ▸ (show (j.face e w).Live (fare I y b) from start)) _
  have final : x.stamp.Final e.st := st.symm ▸ final
  have m : x.Global e :=
    ⟨k,fun _ a => final.to_use t a.toParcel (.of_forall fun _ => disjoint_compl_left)⟩
  obtain ⟨_,pl,z⟩ := h.cast c st k v live
  rw [f] at pl z
  exact ⟨_, pl,z.mpr (fun a =>
    Upper.Theorem.cruise (KeystoneLaw.kept h.guardian.key).flat
      (q.sailing a) _ c.arm _ st m live)⟩

end Airs

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ambo
