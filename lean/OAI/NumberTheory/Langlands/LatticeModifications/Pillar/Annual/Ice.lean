module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Pond
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Exchange
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Reports
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone

/-!
# Raw prices in the presence of tall lamps

Suppose f : X₀ → X with cokernel scarce at every light height. Test
prices of a cut pair at X. When the stricter cut goes deep at some
light height, **all price tests reduce to pulling back both cuts**.

Also works for a square and amplifications by rank-one carriers.

Snap billing costs, avoiding any finiteness assumptions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual

open PIT Supply Pond Fire Filter
open scoped Ac

variable {I σ H : Type} [AddCommGroup H] {M : Machine I} {p : Lamps M}
  {s : Station I} {O : Orchard σ} {q : Annual s p O H}
variable {m : I → Marker}

variable {X Y Z : Battery M}

abbrev Cut (p : Lamps M) (X : Battery M) := ∀ i, (p i).Cut (X i)
abbrev Arrow (p : Lamps M) (X Y : Battery M) :=
  ∀ i, Mor ((p i).eval (X i)) ((p i).eval (Y i))

def pre (f : Arrow p X Y) (T : Cut p Y) : Cut p X := fun i => (f i).pull (T i)
def send (f : Arrow p X Y) (U : Cut p X) : Cut p Y := fun i => (f i).push (U i)

variable (q m)

def raw (U V : Cut p X) :=
  (q.cash m).exch (fun i => lag (len _) (U i) (V i))


theorem raw_eq (U V : Cut p X) :
    q.raw m U V = (q.cash m).gap (H := q.shop) U V :=
  (q.cash m).exch_sub ..

theorem raw_pos (U V : Cut p X) : 0 ≤ q.raw m U V := by
  rw [raw_eq]; apply Cash.gap_nonneg

theorem raw_triangle (U V W : Cut p X) :
    q.raw m U W ≤ q.raw m U V + q.raw m V W := by
  simp only [raw_eq]; exact Cash.gap_triangle ..

theorem raw_zero {U V : Cut p X} (h : ∀ᶠ i in s.U.f, U i ≤ V i) :
    q.raw m U V = 0 := by
  rw [raw,← (q.cash m).exch_zero]
  exact (q.cash m).exch_eq (h.mono fun _ h => by rw [lag,sup_eq_right.mpr h,sub_self])

theorem raw_pre (f : Arrow p X Y) (U : Cut p X) (V : Cut p Y) :
    q.raw m U (pre f V) = q.raw m (send f U) V :=
  (q.cash m).exch_eq (Eventually.of_forall fun _ => lag_pull ..)

structure Touch (U V : Cut p X) : Prop where
  le : q.raw m U V = 0
  ge : q.raw m V U = 0

variable {q m} {U V W : Cut p X}

theorem raw_trans (a : q.raw m U V = 0) (b : q.raw m V W = 0) : q.raw m U W = 0 := by
  refine le_antisymm ((q.raw_triangle m U V W).trans ?_) (q.raw_pos ..)
  rw [a,b,zero_add]

theorem raw_push (a : q.raw m U V = 0) (f : Arrow p X Y) :
    q.raw m (send f U) (send f V) = 0 := by
  rw [← raw_pre]
  exact raw_trans a (q.raw_zero _ (Eventually.of_forall fun _ => (Mor.push_le_iff ..).mp le_rfl))

theorem raw_pull (a : q.raw m U V = 0) (f : Arrow p Y X) :
    q.raw m (pre f U) (pre f V) = 0 := by
  rw [raw_pre]
  exact raw_trans (q.raw_zero _ (Eventually.of_forall fun _ => (Mor.push_le_iff ..).mpr le_rfl)) a

theorem raw_join (a : q.raw m U W = 0) (b : q.raw m V W = 0) : q.raw m (U ⊔ V) W = 0 := by
  refine le_antisymm ?_ (q.raw_pos ..)
  calc
    _ ≤ q.raw m U W + q.raw m V W := by
      rw [raw,raw,raw,← Cash.exch_add]
      exact (q.cash m).exch_le (Eventually.of_forall fun _ => lag_sup ..)
    _ = 0 := by rw [a,b,zero_add]

theorem raw_meet (a : q.raw m W U = 0) (b : q.raw m W V = 0) : q.raw m W (U ⊓ V) = 0 := by
  refine le_antisymm ?_ (q.raw_pos ..)
  calc
    _ ≤ q.raw m W U + q.raw m W V := by
      rw [raw,raw,raw,← Cash.exch_add]
      exact (q.cash m).exch_le (Eventually.of_forall fun _ => lag_meet ..)
    _ = 0 := by rw [a,b,zero_add]

theorem Touch.symm (a : q.Touch m U V) : q.Touch m V U := ⟨a.ge,a.le⟩

theorem Touch.trans (a : q.Touch m U V) (b : q.Touch m V W) :
    q.Touch m U W := ⟨raw_trans a.le b.le,raw_trans b.ge a.ge⟩

theorem touch_of (h : ∀ᶠ i in s.U.f, U i = V i) : q.Touch m U V :=
  ⟨q.raw_zero m (h.mono fun _ e => e.le),q.raw_zero m (h.mono fun _ e => e.ge)⟩

theorem Touch.price {U' V' : Cut p X} (a : q.Touch m U U') (b : q.Touch m V V') :
    q.raw m U V = q.raw m U' V' := by
  have h (D Y Z W : Cut p X) (x : q.raw m D Z = 0) (y : q.raw m W Y = 0) :
      q.raw m D Y ≤ q.raw m Z W := by
    refine (q.raw_triangle m D Z Y).trans ?_
    rw [x,zero_add]
    exact (q.raw_triangle m Z W Y).trans (by rw [y,add_zero])
  exact le_antisymm (h _ _ _ _ a.le b.ge) (h _ _ _ _ a.ge b.le)

theorem Touch.pull (a : q.Touch m U V) (f : Arrow p Y X) :
    q.Touch m (pre f U) (pre f V) :=
  ⟨raw_pull a.le f, raw_pull a.ge f⟩

theorem Touch.inf {J : Type*} (w : Finset J) {f : Arrow p X Y}
    (a : J → Cut p Y) (b : J → Cut p X)
    (h : ∀ j, q.Touch m (pre f (a j)) (b j)) :
    q.Touch m (pre f (fun i => w.inf fun j => a j i))
      (fun i => w.inf fun j => b j i) := by
  classical
  have z {D Y U V : Cut p X} (x : q.raw m D U = 0) (y : q.raw m Y V = 0) :
      q.raw m (D ⊓ Y) (U ⊓ V) = 0 :=
    raw_meet (raw_trans (q.raw_zero m (Eventually.of_forall fun _ => inf_le_left)) x)
      (raw_trans (q.raw_zero m (Eventually.of_forall fun _ => inf_le_right)) y)
  induction w using Finset.induction_on with
  | empty => exact touch_of (Eventually.of_forall fun _ => by simp [pre])
  | insert j w _ ih =>
    unfold pre
    simp only [Finset.inf_insert,Mor.pull_inf]
    exact ⟨z (h j).le ih.le,z (h j).ge ih.ge⟩

def Frost (n : I → ℕ) (U : Cut p X) (s : Station I) :=
  ∀ᶠ i in s.U.f, cap (p i) (n i) _ ≤ U i

def Tall (s : Station I) (U : Cut p X) :=
  ∃ n, Light s p n ∧ Frost n U s

def Dense (s : Station I) (m) (f : Arrow p X Y) :=
  ∀ n, Light s p n → Scarce s p n m (fun i => (f i).range.quot)

theorem Tall.pull (t : Tall s U) (f : Arrow p Y X) : Tall s (pre f U) := by
  obtain ⟨n,l,c⟩ := t
  exact ⟨n,l,c.mono fun i a => (Mor.push_le_iff ..).mp ((push ..).trans a)⟩

theorem bill_zero {n A} (r : q.Ready) (a : Scarce s p n m A) :
    (q.cash m).exch (fun i => bill (p i) (n i) (A i)) = 0 := by
  change _ = s.U.std (0:ℝ)
  rw [← Cash.pays_iff]
  unfold Scarce at a
  have t := a.div_const q.rate
  rw [zero_div] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t ?_ ?_
  · intro i
    dsimp only
    rw [cash_eq r.toValid]
    exact div_nonneg (nonneg ..) (mul_pos (div_pos (pay_station_pos ..) (p i).pos) r.rate).le
  · intro i
    dsimp only
    rw [cash_eq r.toValid, ← div_div]
    apply div_le_div_of_nonneg_right _ r.rate.le
    rw [div_div_eq_mul_div,mul_comm _ (p i).factor,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((Pond.le ..).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (blur_nonneg ..))) (pay_station_pos ..).le

theorem Dense.price {f : Arrow p Y X} (d : Dense s m f) (r : q.Ready) (t : Tall s V) :
    q.raw m U V = q.raw m (pre f U) (pre f V) := by
  obtain ⟨n,l,c⟩ := t
  rw [raw_pre]
  apply le_antisymm
  · calc
      _ ≤ q.raw m (send f (pre f U)) V +
          (q.cash m).exch (fun i => bill (p i) (n i) (f i).range.quot) := by
            rw [raw,raw,← Cash.exch_add]
            apply Cash.exch_le
            filter_upwards [c] with i ci
            rw [send,pre,Mor.push_pull]
            exact Pond.dense _ _ _ _ ci
      _ = _ := by rw [bill_zero r (d n l), add_zero]
  · refine (q.raw_triangle m _ U V).trans ?_
    rw [q.raw_zero m, zero_add]
    exact Eventually.of_forall fun _ => (Mor.push_le_iff ..).mpr le_rfl

def amp (U : Cut p X) (E : Battery M) : Cut p (fun i => X i ⊗ₒ E i) :=
  fun i => (p i).wr (U i) (E i)

def amplified (f : Arrow p X Y) (E : Battery M) :
    Arrow p (fun i => X i ⊗ₒ E i) (fun i => Y i ⊗ₒ E i) :=
  fun i => (p i).eye.active.wr (f i) (E i)

variable {E : Battery M} {f : Arrow p X Y}

theorem Tall.amplify (t : Tall s U) (g : ∀ᶠ i in s.U.f, (p i).Good) : Tall s (amp U E) := by
  obtain ⟨n,l,c⟩ := t
  refine ⟨n,l,?_⟩
  filter_upwards [c,g] with i ci gi
  rw [← wr_cap _ _ gi]
  exact gi.bright.wr_mono ci _

theorem Dense.amplify (d : Dense s m f) (g : ∀ᶠ i in s.U.f, (p i).Good)
    (a : RankOne M s.U E) : Dense s m (amplified f E) := by
  intro n l
  apply (d n l).congr'
  filter_upwards [g,a] with i gi ai
  rw [amplified, ← gi.bright.wr_range, wr_quot _ gi,ai,mul_one]

theorem Touch.amplify {W : Cut p Y} (t : q.Touch m (pre f W) U)
    (g : ∀ᶠ i in s.U.f, (p i).Good) (a : RankOne M s.U E) :
    q.Touch m (pre (amplified f E) (amp W E)) (amp U E) := by
  have eq (A B : Cut p X) : q.raw m (amp A E) (amp B E) = q.raw m A B := by
    apply Cash.exch_eq
    filter_upwards [g,a] with i gi ai
    rw [lag,amp,amp,← gi.bright.wr_sup,gi.bright.len_wr,gi.bright.len_wr,
      ai,mul_one,mul_one]
    rfl
  refine Touch.trans (V := amp (pre f W) E) (touch_of ?_) ⟨(eq ..).trans t.le,(eq ..).trans t.ge⟩
  exact g.mono fun _ gi => (gi.bright.wr_pull ..).symm

theorem square_raw {X' Y' : Battery M} {f : Arrow p X' X} {g : Arrow p Y' Y}
    (d : Dense s m f) (r : q.Ready)
    {W : Cut p Y} {U' : Cut p X'} {W' : Cut p Y'}
    (t : Tall s W) (u : q.Touch m (pre f U) U') (w : q.Touch m (pre g W) W')
    {h : Arrow p X Y} {h' : Arrow p X' Y'}
    (sq : ∀ᶠ i in s.U.f, f i ≫ₐ h i = h' i ≫ₐ g i) :
    q.raw m (send h U) W = q.raw m (send h' U') W' := by
  rw [← raw_pre,d.price r (t.pull h),← raw_pre]
  refine u.price ((touch_of ?_).trans (w.pull h'))
  filter_upwards [sq] with i hi
  simp only [pre,← Mor.seq_pull, hi]

end OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual
