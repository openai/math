module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Canal.Streams
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Tolls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Ties at shelf prices

On a tile admitting a tie:

* Weft estimate on thin strips with selectors.
* Accumulate the strips by tiers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar

open Cube Filter
open scoped Ac

variable {I : Type} {U : UFrame I} {H : I → Studio} {n : ℕ} {Y : Yard}

namespace Canal

variable (c : Cash U) (D : Canal H n) (T : Tile Y n)

abbrev Books (Y : Yard) := ∀ s, Shelf H Y (D.X s)
variable (S : D.Books Y)

structure Pumps : Prop where
  tile : T.Coherent
  sparse : D.Sparse
  book (s) : T.Has s → OpenBook Y c (T.z s) (S s)
  carry {s t j e a b} : Step s t j → T.Has s → T.axis j = some e →
    Y.leap e (T.z s) (T.z t) (b-a) → Y.tick (T.z s) a → Y.tick (T.z t) b →
    c.cost (S s a) (D.d t s) (S t b) = 0
  earn {s t j e a b w} : Step s t j → T.Has s → T.axis j = some e →
    Y.leap e (T.z s) (T.z t) (b-a) →
    0 < w → Y.Paid (T.z s) a w → Y.Paid (T.z t) b w →
    U.std (w * Y.gross (T.z s)) ≤ c.cost (S s a) (D.d t s) (S t (addC b w))
  static {s t j a b} : Step s t j → T.Has s → T.axis j = none →
    Y.tick (T.z s) a → Y.tick (T.z s) b →
    c.cost (S s a) (D.d t s) (S t b) = c.gap (S s a) (S s b)

def mark (r : ℝ) : D.Pool := fun s => S s (addC (T.a s) r)

def mass (k) := ∑ s : Layer n k, Y.gross (T.z s)

def drag (k : ℕ) (ε : ℝ) := mass T k - noise n k * (1+n) * ε

namespace Pumps

variable {c D T S} (p : D.Pumps c T S) {k : ℕ} {r u v : ℝ} {s t : Vtx n}

lemma layer (hk : T.lo ≤ k) (s : Layer n k) : T.Has s := by
  unfold Tile.Has; rw [s.property]; exact hk

lemma adv (st : Edge s t) (hs : T.Has s) : T.Has t := by
  unfold Tile.Has; rw [st.level]; exact Nat.le.step hs

include p

lemma tick (hs : T.Has s) (hr : 0 ≤ r) (hr' : r ≤ T.W) :
    Y.tick (T.z s) (addC (T.a s) r) :=
  Yard.slide (p.tile.room _ hs) p.tile.width hr hr'

lemma rise {a b : Y.Fee} (st : Edge s t) (hs : T.Has s)
    (e : b - a = T.a t - T.a s) (ha : Y.tick (T.z s) a) (hb : Y.tick (T.z t) b) :
    c.cost (S s a) (D.d t s) (S t b) = 0 := by
  obtain ⟨j,h⟩ := st.step
  have i := p.tile.step h hs
  cases u : T.axis j with
  | some _ =>
    apply p.carry h hs u _ ha hb
    rw [e]
    rw [u] at i; exact i
  | none =>
    rw [u] at i
    have b' : Y.tick (T.z s) b := i.1 ▸ hb
    rw [p.static h hs u ha b']
    apply (p.book _ hs).anti b' ha
    intro x
    apply sub_nonpos.mp
    change (b-a) x ≤ 0
    rw [e]
    exact sub_nonpos.mpr (i.2 x)

lemma zero (hk : T.lo ≤ k) (hr : 0 ≤ r) (hr' : r ≤ T.W) :
    D.rate c k (D.mark T S r) (D.mark T S r) = 0 := by
  apply c.gated; intro t s
  by_cases h : Edge s.val t.val
  · apply p.rise h (layer hk s) _ (p.tick (layer hk s) hr hr')
      (p.tick (adv h (layer hk s)) hr hr')
    funext x
    simp [addC]
  · rw [p.sparse h,c.cost_zero]

lemma order (hk : T.lo ≤ k) (hr : 0 ≤ r) (ru : r ≤ u) (hu : u ≤ T.W) :
    c.gap (D.stack k (D.mark T S u)) (D.stack k (D.mark T S r)) = 0 := by
  apply c.tied; intro s
  have a := layer hk s
  exact (p.book _ a).anti (p.tick a hr (ru.trans hu)) (p.tick a (hr.trans ru) hu)
    (fun _ => add_le_add le_rfl ru)

lemma tiers (hk : T.At k) (hr : 0 ≤ r) (ru : r ≤ u) (uv : u ≤ v) (hv : v ≤ T.W) :
    D.flow c k (D.mark T S r) (D.mark T S u) + D.flow c k (D.mark T S u) (D.mark T S v) ≤
      D.flow c k (D.mark T S r) (D.mark T S v) := by
  have i l (le : T.lo ≤ l) : D.rate c l (D.mark T S r) (D.mark T S u) +
      D.rate c l (D.mark T S u) (D.mark T S v) ≤ D.rate c l (D.mark T S r) (D.mark T S v) :=
    c.tiers (p.order le hr ru (uv.trans hv)) (p.zero le (hr.trans ru) (uv.trans hv))
      (p.order (Nat.le.step le) (hr.trans ru) uv hv)
  unfold flow
  rw [add_add_add_comm]
  apply add_le_add (i k (le_trans hk (Nat.sub_le ..)))
  split
  · simp
  · exact i _ hk

end Pumps
namespace Pumps
variable (F : Fin n → Y.Fee) (b : Vtx n → Fin n → ℝ)

def selector (r h : ℝ) (s) (j) := addC (T.a s) r + h • F j

def row (r h : ℝ) (j : Fin n) : D.Pool := fun s => S s (selector T F r h s j)

def Thin (ε r h : ℝ) (s : Vtx n) (j : Fin n) : Prop :=
  Y.tick (T.z s) (selector T F r h s j) ∧
  c.gap (D.mark T S r s) (row D T S F r h j s) ≤ U.std (h * (b s j + ε))

variable {c D T S F b} (p : D.Pumps c T S) {r ε h : ℝ}

include p

lemma fabric (hN : 0 < n) (he : 0 < ε) (g : T.Tie F b ε)
    (hr : 0 ≤ r) (hh : 0 < h) (hr' : r+h ≤ T.W)
    (a : ∀ s, T.Has s → ∀ j, Thin c D T S F b ε r h s j) :

    D.Weft c T.lo (D.mark T S r) (D.mark T S (r+h)) (row D T S F r h)
      (fun s j => U.stdHom (h*(b s j+ε))) (U.stdHom (h*((1+n)*ε))) := by
  have x s (hs : T.Has s) := (p.tile.room _ hs) r h hr hh hr'
  have e (s) : addC (addC (T.a s) r) h = addC (T.a s) (r+h) :=
    funext fun _ => add_assoc ..
  have y s (hs : T.Has s) : Y.tick (T.z s) (addC (T.a s) (r+h)) := by
    rw [← e]
    exact (x s hs).tick'
  have z s (hs : T.Has s) :
      c.gap (D.mark T S r s) (D.mark T S (r+h) s) = U.stdHom (h * Y.gross (T.z s)) := by
    rw [mark,mark,← e]
    exact (p.book _ hs).strip hh (x s hs)
  have std : Monotone (U.stdHom (R := ℝ)) := fun _ _ e => (U.std_le).mpr e
  constructor
  · exact p.sparse
  · rw [← map_zero U.stdHom]
    exact std (by positivity)
  · intro s hs
    apply (p.book _ hs).cover hN (fun j => (a s hs j).1) (y s hs)
    intro x
    obtain ⟨j,hj⟩ := g.cover x
    exact ⟨j,by simp [selector,addC,hj,add_assoc]⟩
  · intro s hs j
    apply (p.book _ hs).anti (a s hs j).1 (y s hs)
    intro x
    simp only [selector,Pi.add_apply,Pi.smul_apply,smul_eq_mul,addC]
    linarith [mul_le_mul_of_nonneg_left (g.range j x).2 hh.le]
  · exact fun s hs j => (a s hs j).2
  · intro s hs
    rw [z _ hs,← map_sum,← map_add]
    apply std
    rw [← Finset.mul_sum,← mul_add]
    apply mul_le_mul_of_nonneg_left _ hh.le
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith [g.mass s hs]
  · intro s t st hs j
    apply p.rise st hs _ (a _ hs j).1 (a _ (adv st hs) j).1
    funext x
    simp [selector,addC]
  · intro s t j st hs
    rw [← map_add]; apply std
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hh.le
    linarith [g.balance st hs,show 0 ≤ (n:ℝ)*ε by positivity]
  · intro s t j st hs
    have ht := adv st.edge hs
    have i := p.tile.step st hs
    cases w : T.axis j with
    | some _ =>
      left
      rw [w] at i
      rw [z _ hs,mark,mark,← e]
      apply p.earn st hs w _ hh (x _ hs) (x _ ht)
      rw [show addC (T.a t) r - addC (T.a s) r = T.a t - T.a s by funext x; simp [addC]]
      exact i
    | none =>
      right
      rw [w] at i
      have ht' : Y.tick (T.z s) (selector T F r h t j) := by
        rw [i.1]
        exact (a _ ht j).1
      unfold mark row
      rw [p.static st hs w (x _ hs).tick ht']
      apply (p.book _ hs).mask (x _ hs).tick ht' (a _ hs j).1
      intro x
      by_cases jx : F j x = 0
      · left; simp [selector,jx]
      · right; simp [selector,addC,g.equal st hs w x jx]

lemma local_bound {k} (hk : T.At k) (hN : 0 < n) (he : 0 < ε) (g : T.Tie F b ε)
    (hr : 0 ≤ r) (hh : 0 < h) (hr' : r+h ≤ T.W)
    (a : ∀ s, T.Has s → ∀ j, Thin c D T S F b ε r h s j) :
    U.stdHom (h * drag T k ε) ≤ D.flow c k (D.mark T S r) (D.mark T S (r+h)) := by
  have low := (p.fabric hN he g hr hh hr' a).pooled hk
  apply le_trans _ (sub_le_iff_le_add.mpr low)
  rw [show h * drag T k ε = h * mass T k - noise n k * (h * ((1+n)*ε)) by unfold drag; ring]
  rw [map_sub, map_mul U.stdHom (noise n k : ℝ), map_natCast]
  apply sub_le_sub _ le_rfl
  rw [mass,Finset.mul_sum,map_sum]
  apply Finset.sum_le_sum; intro s _
  have hs := layer (le_trans hk (Nat.sub_le ..)) s
  rw [mark,mark,show addC (T.a s) (r+h) = addC (addC (T.a s) r) h
    from funext fun _ => (add_assoc ..).symm]
  exact ((p.book _ hs).strip hh (p.tile.room _ hs r h hr hh hr')).ge

lemma all {k} (hk : T.At k) (hN : 0 < n) (he : 0 < ε) (g : T.Tie F b ε) :
    U.stdHom (T.W * drag T k ε) ≤ D.flow c k (D.mark T S 0) (D.mark T S T.W) := by
  have e : ∀ᶠ m : ℕ in atTop, ∀ s, T.Has s → ∀ j, ∀ k < m,
      Thin c D T S F b ε (k * (T.W / m)) (T.W / m) s j := by
    apply eventually_all.mpr; intro s
    apply eventually_all.mpr; intro hs
    apply eventually_all.mpr; intro j
    exact (p.book _ hs).tail p.tile.width (p.tile.room _ hs) (g.pledge s hs j) ε he
  obtain ⟨m,hm,u⟩ := ((eventually_gt_atTop 0).and e).exists
  let h := T.W / m
  have hm' : 0 < (m : ℝ) := by positivity
  have hh : 0 < h := div_pos p.tile.width hm'
  have hc : m * h = T.W := mul_div_cancel₀ _ hm'.ne'
  suffices ∀ l : ℕ, l ≤ m → U.stdHom (l*h * drag T k ε) ≤
      D.flow c k (D.mark T S 0) (D.mark T S (l*h)) by
    simpa only [hc] using this m le_rfl
  intro l le
  induction l with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, map_zero]
    exact D.flow_nonneg ..
  | succ l ih =>
    have up : l*h + h ≤ T.W := by
      rw [← hc,← add_one_mul, ← Nat.cast_succ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) hh.le
    rw [Nat.cast_succ, add_one_mul, add_mul, map_add]
    have hr : 0 ≤ l*h := mul_nonneg (Nat.cast_nonneg _) hh.le
    refine le_trans (add_le_add (ih (by omega)) (p.local_bound hk hN he g hr hh up ?_)) ?_
    · exact fun s hs j => u _ hs j l le
    · exact p.tiers hk le_rfl hr (le_add_of_nonneg_right hh.le) up

end Pumps
end Canal
end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
