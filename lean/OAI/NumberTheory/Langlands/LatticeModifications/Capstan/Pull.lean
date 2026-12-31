module

public import OAI.NumberTheory.Langlands.LatticeModifications.Capstan.Port
public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.DiceDefs
public import OAI.NumberTheory.Langlands.Calibration.VibratoAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Capstan.Wake
import OAI.NumberTheory.Langlands.Calibration.Automatic
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.SupportUtil
import OAI.NumberTheory.Langlands.Price.Distance

/-!
# Winning a dicing game with finite price demands

Given a `Diced` certificate, at high enough price we can make
the buffered tree of regions for calibration.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Capstan

open DG Calibration Collapse

/-! ## The binary indexing trick -/

/-- A chain of buffered constraints starting at its coarsest. -/
private structure Strap (d : Desk) (B : ℕ) where
  cost : ℕ → d.E
  inset {i j : ℕ} : i < j → j ≤ B → Inset d (cost j) (cost i)

variable {d : Desk} {B : ℕ}

/-- Re-index a strip so as to be complementary at a
prescribed buffer number `b`. -/
private lemma duo (p : d.Strip (2 * B)) {b : ℕ} (pos : 0 < b) (small : b ≤ B) :
    ∃ e f : Strap d B, e.cost 0 = p.yes 0 ∧ f.cost 0 = p.no (2 * B) ∧
      e.cost b + f.cost b = d.top := by
  let u (i : ℕ) := if i = 0 then 0 else B - b + i
  have site : u b = B := by dsimp [u]; split <;> omega
  have up {i} (h : i ≤ B) : u i ≤ 2 * B := by dsimp [u]; split <;> omega
  have inc {i j} (h : i < j) : u i < u j := by dsimp [u]; split_ifs <;> omega
  let e : Strap d B :=
    ⟨fun i => p.yes (u i), fun h k =>
      ⟨_, p.sum (up (le_trans h.le k)), .inr (p.buffer (inc h) (up k))⟩⟩
  let f : Strap d B :=
    ⟨fun i => p.no (2 * B - u i), fun h k =>
      ⟨_, (add_comm ..).trans (p.sum (Nat.sub_le _ _)),
        .inl (p.buffer (Nat.sub_lt_sub_left ((inc h).trans_le (up k)) (inc h))
          (Nat.sub_le _ _))⟩⟩
  refine ⟨e, f, rfl, rfl, ?_⟩
  dsimp [e, f]
  rw [site, show 2 * B - B = B by omega]
  exact p.sum (by omega)

/-! ## Pricing some constraints -/

namespace Wheel

variable {C D : DGCat.{0}} [Stable C] [Stable D]
    {W : Wheel d C D} {Q : Price D.triCat}

private lemma append {a b} :
    W.Low Q (a ++ b) ↔ W.Low Q a ∧ W.Low Q b := by
  simp only [Low, List.mem_append, or_imp, forall_and]

private def toll (W : Wheel d C D) (l : List (Strap d B)) : List d.E :=
  l.flatMap fun e => (List.range B).map fun i => W.k • e.cost i

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N] [AllLengths N]

namespace Ready

variable {P : Price C.triCat} {S : ActionA C.triCat.ac N} (h : W.Ready P Q S)
    {l : List (Strap d B)} {i j : ℕ} {X Y Z : C.triCat}

/-- At a given buffer number, all the strap constraints. -/
private def region (l : List (Strap d B)) (i : ℕ) : Region S :=
  Region.ofThick (p := fun X => ∀ e ∈ l, W.zone (e.cost i) X) h.regular
    (TriCat.thick_forall fun _ => TriCat.thick_forall fun _ => W.thick _)

private lemma anti (ij : i ≤ j) (oj : j ≤ B) : h.region l j ≤ h.region l i := by
  rcases ij.eq_or_lt with rfl | lt
  · exact le_rfl
  · exact fun _ a e he => W.sub (e.inset lt oj) _ (a e he)

private lemma keep (k : W.Keeps X Y) (x : h.region l i X) : h.region l i Y :=
  fun e he => k _ (x e he)

private lemma new {e : Strap d B} (x : W.zone (e.cost i) X) (y : h.region l i X) :
    h.region (e :: l) i X := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact x
  · exact y f hf

private lemma land {e : Strap d B} (k : W.Lands (e.cost i) X Y) (x : h.region l i X) :
    h.region (e :: l) i Y :=
  h.new k.1 (h.keep k.2 x)

section

variable (low : W.Low Q (W.toll l))
include low

private lemma erode (oi : i + 1 ≤ B)
    (t : C.triCat.ext X Y Z) {a b : ℝ}
    (x : P.High a X) (z : P.Low b Z)
    (gap : b + 1 / 1000 ≤ a + 1) (hy : h.region l (i + 1) Y) :
    h.region l i X ∧ h.region l i Z := by
  have go (e : Strap d B) (he : e ∈ l) : W.zone (e.cost i) X ∧ W.zone (e.cost i) Z := by
    have mem : W.k • e.cost i ∈ W.toll l :=
      List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨i, List.mem_range.mpr oi, rfl⟩⟩
    exact h.retain (e.inset i.lt_succ_self oi) (low _ mem) t x z gap (hy e he)
  exact ⟨fun e he => (go e he).1, fun e he => (go e he).2⟩

private lemma pad (i) (oi : i + 1 ≤ B) : Pad P (h.region l (i + 1)) (h.region l i) where
  le := h.anti i.le_succ oi
  cut disp t := h.erode low oi t.2.2 (disp.symm.high t.1) (disp.symm.low t.2.1) (by linarith)

private lemma spread (i) (oi : i + 8 ≤ B) :
    Spread P (h.region l (i + 8)) (h.region l i) :=
  ⟨_, _, _, _, _, _, _,
    h.pad low (i + 7) oi, h.pad low (i + 6) (by omega), h.pad low (i + 5) (by omega),
    h.pad low (i + 4) (by omega), h.pad low (i + 3) (by omega), h.pad low (i + 2) (by omega),
    h.pad low (i + 1) (by omega), h.pad low i (by omega)⟩

/-! ## Branching -/

private lemma split {e f : Strap d B} {b : ℕ} (ob : b + 4 ≤ B)
    (eq : e.cost b + f.cost b = d.top)
    (cheap : W.Low Q (W.tests (e.cost b) (f.cost b))) :
    Split P (h.region l (b + 4)) (h.region (e :: l) b) (h.region (f :: l) b) := by
  have cleave (i) (bi : b ≤ i) (oi : i + 1 ≤ B) :
      Cleave P (h.region (e :: l) b) (h.region (f :: l) b)
        (h.region l (i + 1)) (h.region l i) := by
    refine ⟨h.anti i.le_succ oi, ?_⟩
    intro X p n x
    obtain ⟨A, Z, t, ea, fz, an, zn⟩ := h.narrow eq cheap n
    obtain ⟨a, z⟩ := h.erode low oi t an.1 zn.2 (by linarith) x
    have oi' := i.le_succ.trans oi
    exact ⟨A, Z, t, a, z,
      h.new ea (h.anti bi oi' _ a), h.new fz (h.anti bi oi' _ z), an, zn⟩
  refine ⟨_, _, _, _, h.pad low (b + 3) ob, cleave (b + 2) (by omega) (by omega),
    h.pad low (b + 1) (by omega), cleave b le_rfl (by omega), ?_⟩
  intro a
  obtain ⟨D, joint, left, right, keep, deep⟩ := h.wake eq cheap a
  refine ⟨D, ?_, fun p X _ => deep p X⟩
  exact {
    joint := fun x => ⟨h.land (joint _).1 x, h.land (joint _).2 x⟩
    left := h.land (left _)
    right := h.land (right _)
    tail_left := fun _ => h.keep (keep _)
    tail_right := fun _ => h.keep (keep _) }

end

end Ready

/-! ## Playing the game -/

/-- With `k` rounds left, win at buffer number `12 * k + 8`. The
finite list of cheapness demands is chosen in advance of the
price. -/
private lemma game (W : Wheel d C D) {s : d.Script} {r k}
    (dice : d.Diced s (2 * B) r k) (ok : 12 * k + 8 ≤ B)
    (l : List (Strap d B)) (eq : l.map (fun e => e.cost 0) = r) :
    ∃ u, ∀ {P Q} {S : ActionA C.triCat.ac N} (h : W.Ready P Q S),
      W.Low Q u → ∀ {g}, W.Agrees P S s g →
      VibratoTree P g (h.region l (12 * k + 8)) := by
  induction dice generalizing l with
  | @leaf r k _ cert =>
    refine ⟨W.toll l, ?_⟩
    intro P Q S h low g agrees
    obtain ⟨f, hf, good⟩ := agrees _ _ cert
    refine .leaf (h.spread low _ ok) hf ?_
    intro X x
    have x₀ : h.region l 0 X := h.anti (Nat.zero_le (12 * k)) (by omega) X x
    refine good X (Joint.iff_forall.mpr ?_)
    rw [← eq]
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact x₀ e he
  | @node r k p _ _ yes no =>
    have room : 12 * k + 8 ≤ B := by omega
    obtain ⟨e, f, first, second, test⟩ := duo p (by omega) room
    obtain ⟨u, yes⟩ := yes room (e :: l) (by rw [List.map_cons, first, eq])
    obtain ⟨v, no⟩ := no room (f :: l) (by rw [List.map_cons, second, eq])
    refine ⟨W.toll l ++ W.tests (e.cost (12 * k + 8)) (f.cost (12 * k + 8)) ++ u ++ v, ?_⟩
    intro P Q S h low g agrees
    rw [append, append, append] at low
    obtain ⟨⟨⟨toll, cheap⟩, lu⟩, lv⟩ := low
    -- 8 pads + 4 split-steps reach the prescribed buffer
    -- of the children precisely.
    exact .fork (h.spread toll (12 * k + 8 + 4) ok) (h.split toll (by omega) test cheap)
      (yes h lu agrees) (no h lv agrees)

end Wheel

public theorem earn_of_vibrato {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    [TensorMeasured N] [AllLengths N] [VibratoAPI N]
    {s : d.Script} {k} (dice : d.Diced s ((k + 1) * 128) [] k) :
    Earn N d s := by
  rw [show (k + 1) * 128 = 2 * ((k + 1) * 64) by omega] at dice
  intro C D _ _ W
  obtain ⟨u, win⟩ := W.game (N := N) dice (by omega) [] rfl
  refine ⟨u, ?_⟩
  intro P Q S h low lit comp g charge bound agrees
  refine VibratoAPI.root h.regular lit comp charge bound (win h low agrees) ?_
  intro X e he
  cases he

end OAI.NumberTheory.Langlands.LatticeModifications.Capstan
