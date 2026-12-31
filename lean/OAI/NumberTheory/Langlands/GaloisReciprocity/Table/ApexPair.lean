module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Apex
import Mathlib.Tactic.Linarith

/-!
# Pair optimality descends to a zoom
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open Filter Topology
open Zoom

variable {t : Terrain}

/-- Unary averaged pair. -/
def par {E : Desk t} (q : E.Pair) : Pair E.F.Single q.ambient.Single where
  lo := (pb q.low).toBoundedLatticeHom
  hi := (pb q.high).toBoundedLatticeHom
  rank_lo := q.low.rk_app
  rank_hi := q.high.rk_app

lemma par_wins {E : Desk t} {q : E.Pair} (h : q.Optimal) (x s) :
    ∃ y, (par q).Wins x s (E.hf y) := by
  obtain ⟨y,hy⟩ := h Unit (fun _ => x) (fun _ => 1) (fun _ => zero_le_one) s
  exact ⟨y,fun z => by simpa only [Desk.Pair.score, one_mul, Fintype.sum_unique] using! hy z⟩

lemma par_optimal {E : Desk t} {q : E.Pair} (h : q.Optimal) : (par q).Optimal := by
  intro x s
  obtain ⟨y,g⟩ := par_wins h x s
  exact ⟨_,q.horizontal y,g⟩

lemma Pair.unique_win {L W : Type} [CompleteLattice L] [CompleteLattice W]
    [Ranked L] [Ranked W] (p : Pair L W) {x y}
    (h : p.Flat x) (e : p.Wins x (1/2) y) : x = y :=
  le_antisymm (e.cross (wins_one.mpr h.ge) (by norm_num))
    ((wins_zero.mpr h.le).cross e (by norm_num))

lemma par_flat {E : Desk t} {q : E.Pair} (h : q.Optimal) (x) :
    (par q).Flat x ↔ E.Horiz x := by
  constructor
  · intro hx
    obtain ⟨y,g⟩ := par_wins h x (1/2)
    exact ⟨y,((par q).unique_win hx g).symm⟩
  · rintro ⟨y,rfl⟩
    exact q.horizontal y

variable {D : Series t}

def Series.Matches.Best (M : D.Matches) : Prop := ∀ i, (M.q i).Optimal

namespace Apex

variable (a : Apex D) (M : D.Matches)

lemma gain_lim {x y : a.F} {u v} (hx : D.z.see u = x.val) (hy : D.z.see v = y.val) (s) :
    Tendsto (fun i => D.z.m i * (par (M.q i)).gain (u i) s (v i)) late
      (𝓝 ((a.pair M).gain x s y)) := by
  let w := (a.pair M).lo x ⊓ (a.pair M).hi y
  have lim := weighs_rk _ w
    (fun i => (par (M.q i)).lo (u i) ⊓ (par (M.q i)).hi (v i)) (by
      change M.low (D.z.see u) ⊓ M.high (D.z.see v) = _
      rw [hx,hy]
      rfl)
  apply (lim.sub ((weighs_rk _ y v hy).const_mul s)).congr
  intro i
  rw [Pair.gain, mul_sub, mul_left_comm s]

lemma wins (h : M.Best) (x : a.F) (s) :
    ∃ y : a.F, D.Horiz y.val ∧ (a.pair M).Wins x s y := by
  obtain ⟨v,hv,hv'⟩ := (D.horiz_iff _).mp a.horiz
  have rep (z : a.F) : ∃ w, D.z.see w = z.val ∧ w ≤ v :=
    D.z.rep_le (by rw [hv]; exact z.2)
  obtain ⟨u,hu,_⟩ := rep x
  choose w hw hw' e using fun i => (par_optimal (h i)).interval (par (M.q i)).flat_bot
    ((par_flat (h i) _).mpr (hv' i)) bot_le (u i) s
  let y : a.F := ⟨D.z.see w, (D.z.monotone (fun i => (hw i).2)).trans_eq hv⟩
  refine ⟨y,(D.horiz_iff _).mpr ⟨w,rfl,fun i => (par_flat (h i) _).mp (hw' i)⟩, fun z => ?_⟩
  obtain ⟨t,ht,ht'⟩ := rep z
  exact le_of_tendsto_of_tendsto (a.gain_lim M hu ht s)
    (a.gain_lim M (y:=y) hu (v:=w) rfl s) (D.z.mn.mono fun i hi =>
      mul_le_mul_of_nonneg_left (e i (t i) ⟨bot_le,ht' i⟩) hi)

variable {M}

lemma optimal (h : M.Best) : (a.pair M).Optimal := by
  intro x s
  obtain ⟨y,hy,e⟩ := a.wins M h x s
  exact ⟨y,a.flat _ hy,e⟩

lemma flat_iff (h : M.Best) {x} : (a.pair M).Flat x ↔ D.Horiz x.val := by
  refine ⟨fun hx => ?_,a.flat _⟩
  obtain ⟨y,hy,e⟩ := a.wins M h x (1/2)
  rwa [(a.pair M).unique_win hx e]

end Apex

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
