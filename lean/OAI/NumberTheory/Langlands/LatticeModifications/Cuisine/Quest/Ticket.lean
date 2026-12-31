module

public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRevenue
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Shines
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Strike
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chest.Live.OpenChest
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Complete

/-!
# Single-mask ticket
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open PIT Supply LongBridge Mandate Filter

open scoped Ac

variable [Serre.Available.{0}]

lemma ker_read {I : Type} {U : UFrame I} {M : Machine I} {L : Lamps M}
    [U.CI] {d : WheelDial U L} {a : Batch M.N} {A : Type}
    (x : Chest A d a) (h : x.Live) (g : (x.vault.ports a).Good U)
    (j : ℚ) (m : A) {t : ℝ} (ht : 0 ≤ t) :
    g.sq.pull ((lamp U L).sub (x.K0 j m)) ≤
      x.cabin.icon.push (d.get (x.prism.L m j t)) ⊔ g.sq.lo := by
  erw [x.K0_image g, Sq.pull_push]
  refine sup_le (inf_le_left.trans ?_) le_sup_right
  have hw := h.flat.valid.pos.le
  have low :
      x.cabin.icon.push (d.get (x.prism.M.move (-d.W))) = g.sq.lo := by
    rw [h.flat.get_move_neg hw h.le, ← Mor.seq_push, d.natural, Mor.seq_push]
    exact h.stable.low.trans g.sq_lo.symm
  have z : x.prism.M.move (-d.W) ≤ BL.base _ :=
    le_trans (shift_le _ (neg_nonpos.mpr hw)) h.le
  rw [← low, sup_comm, ← Mor.push_sup, ← h.flat.get_sup z]
  apply Mor.push_mono
  apply Dial.get_mono
  rw [sup_comm]
  exact Pane.Reach.slit_le _ _ _ _ ht

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {M : Machine I} {P : Site l y}

variable (r : Cab M P)

abbrev vault : Vault r.lamp :=
  Clerk.base (s := P.s) r.wheel (dial r) r.screen 0

abbrev cash (a : Batch M.N) := (vault r).cash r.U a

def pre (j : ℚ) (x : Qty) (a : Batch M.N) (m : Worth.Mask S) : Sb (cash r a) :=
  (chest r m x a).K0 j m

abbrev income (_r : Cab M P) (j : ℚ) (x : Qty) (k : ℝ) := fun m => k * fee P j x m

structure Ticket (Ω : Worth.Mask S) (j : ℚ) (x : Qty) (a : Batch M.N) (k : ℝ) :
    Prop where
  live : (chest r Ω x a).Live
  view : ∃ b : Pane.Law, b.ok j ∧
    (chest r Ω x a).prism.film.View (Worth.mass Ω) b ∧
    b.B j = k / r.W * rate P j x
  top : (vault r).cut r.U a false = ⊤
  deep {m : Worth.Mask S} (le : m ≤ Ω) {t : ℝ} (ht : 0 ≤ t)
    (R : Receipts M a) (hR : Receipts.Valid r.U R) :
      ∃ T ≥ 0, let z := chest r Ω x a
               z.cabin.icon.push ((dial r).get (z.prism.L m j T)) ≤
               (wheel r.U r.lamp).fuse.cut ((r.screen (Worth.link P.s m j t)).claim R)

variable {r} {c : CurtainFor r} {Ω : Worth.Mask S} {j : ℚ}
  {x : Qty} {a : Batch M.N} {k : ℝ}

namespace Ticket

lemma ray (tk : Ticket r Ω j x a k)
    (g : Glass r.U c) (fits : (plank r.U r.bare.lamp).ok (glow r.bare.lamp a)) :
    Ray g (vault r) a where
  fits := fits
  good := tk.live.good
  high := tk.top
  low := by
    apply tk.live.stable.low.symm.trans
    have high := tk.live.stable.high.trans tk.top
    rw [Cabin.tail, high, tk.live.flat.valid.τ_W]
    exact Mor.push_top _

lemma clip {m : Worth.Mask S} (le : m ≤ Ω) :
    pre r j x a m = (chest r Ω x a).K0 j m := by
  let v := Clerk.pick r.wheel r.lamp x a
  let c := Clerk.filmCut (s := P.s) r.wheel (dial r) r.screen v.a
  let f (t : Worth.Mask S) : Sb (cash r a) :=
    Classical.epsilon fun T => ∀ g : ((vault r).ports a).Good r.U,
      (lamp r.U r.lamp).sub T = g.sq.push (v.icon.push ((dial r).get
        (Pane.slit (c 0) (fun i b => c (0 + Worth.link P.s t i b)) j r.W)))
  exact congrArg f (show m ⊓ m = Ω ⊓ m by rw [inf_idem, inf_eq_right.mpr le])

lemma localRevenue [Strike] (ci : r.U.CI) (tk : Ticket r Ω j x a k) :
    LocalRevenue Ω (pre r j x a) (income r j x k) ((chest r Ω x a).beta Ω j) := by
  obtain ⟨b, o, v, E⟩ := tk.view
  refine ⟨_, _, Strike.assembly ci o tk.live v Ω, fun _ => clip, fun m le => ?_⟩
  have W : r.W ≠ 0 := tk.live.flat.valid.pos.ne'
  change k * fee P j x m = Worth.mass Ω m * r.W * b.B j
  rw [E, fee_clip le]
  field_simp

lemma read [r.U.CI] (tk : Ticket r Ω j x a k)
    (g : ((vault r).ports a).Good r.U)
    {m} (le : m ≤ Ω) {t : ℝ} (ht : 0 ≤ t)
    (R : Receipts M a) (hR : Receipts.Valid r.U R) :
    g.sq.pull ((lamp r.U r.lamp).sub (pre r j x a m)) ≤
      (wheel r.U r.lamp).fuse.cut ((r.screen (Worth.link P.s m j t)).claim R) ⊔ g.sq.lo := by
  obtain ⟨_,ok,h⟩ := tk.deep le ht R hR
  rw [clip le]
  exact (ker_read _ tk.live g j m ok).trans (sup_le_sup h le_rfl)

end Ticket

def Admitted (r : Cab M P) (j : ℚ) (x : Qty) (a : Batch M.N) (k : ℝ) :=
  Snow P j x ∧ ∃ ys m, Swell M (station r) x a ys m k

structure Charter (r : Cab M P) (j : ℚ) (Ω : Worth.Mask S) : Prop where
  ticket {x : Qty} {a : Batch M.N} {k : ℝ} : Admitted r j x a k → Ticket r Ω j x a k
  natural {x x' : Qty} {a a' : Batch M.N} {k k' : ℝ} (wx : Admitted r j x a k)
    (wx' : Admitted r j x' a' k') (f : Tape M a a') :
    ∃ g, ∀ i, (chest r Ω x a).beta Ω j i ≫ₐ g =
      (vault r).map (vault r) r.U f ≫ₐ (chest r Ω x' a').beta Ω j i

structure League (r : Cab M P) (c : CurtainFor r) (j : ℚ) : Prop extends Fair r c where
  charter {Ω : Worth.Mask S} : 0 < Worth.mass Ω Ω → Charter r j Ω

namespace League
variable (h : League r c j)

lemma ray (wx : Admitted r j x a k) : Ray h.toGlass (vault r) a := by
  obtain ⟨Ω, -, pos⟩ := exists_around (⊥ : Worth.Mask S)
  obtain ⟨_, _, z⟩ := wx.2
  exact ((h.charter pos).ticket wx).ray _ (h.fits z)

include h

variable [Strike]

lemma localRevenue (wx : Admitted r j x a k) (pos : 0 < Worth.mass Ω Ω) :
    LocalRevenue Ω (pre r j x a) (income r j x k) ((chest r Ω x a).beta Ω j) :=
  ((h.charter pos).ticket wx).localRevenue h.ci

lemma locals (wx : Admitted r j x a k) : Locals (pre r j x a) (income r j x k) where
  of_ne e := ⟨_, _, h.localRevenue wx (mass_pos_of_ne e)⟩
  around m := by
    obtain ⟨_, le, pos⟩ := exists_around m
    exact ⟨_, le, _, _, h.localRevenue wx pos⟩

variable [LengthComplete (till r.U r.lamp).C]

lemma sends {x' a' k'} (wx : Admitted r j x a k) (wx' : Admitted r j x' a' k')
    (f : Tape M a a') (m) :
    ((vault r).map (vault r) r.U f).push (effective (pre r j x a) m) ≤
      effective (pre r j x' a') m := by
  refine (h.locals wx).sends (h.locals wx') _ (fun n => ?_) m
  obtain ⟨_, le, pos⟩ := exists_around n
  exact ⟨_, le, _, _, _, _, h.localRevenue wx pos, h.localRevenue wx' pos,
    (h.charter pos).natural wx wx' f⟩

lemma assembly (wx : Admitted r j x a k) (pos : 0 < Worth.mass Ω Ω) :
    Assembly Ω (effective (pre r j x a)) (income r j x k) ((chest r Ω x a).beta Ω j) :=
  ((h.localRevenue wx pos).assembly (h.locals wx).maskBound).toEffective

end League

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
