module

import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.Seam

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.PayPrefix
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SingletonMix
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StitchLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tariff

/-!
# A scalar-leakage principle

A compatible scalar can be leaked with a wholly arbitrary wage.
To reach the text scale we prefix with a marker and the right
ballast rank, then de-amplify.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Spin Filter Topology
open scoped Ac

variable {I D : Type} {M : Machine I} {s : Station I}
variable {A : I → Tokens} {m : I → Marker} {x : Qty}

namespace Tariff

def high (M : Machine I) (s : Station I) (m : I → Marker) (A : I → Tokens) : Batch M.N :=
  .word A (reserve M s m)

theorem high_swarm {p : Sheet M.N D} (hp : FreeParcel s p)
    (a : Mark s x A m) (o : s.Open A) (f : Fits s A m p.box.use)
    (w : s.F.White (x+p.tag.width)) :
    Swarm s (x+p.tag.width) ((high M s m A).mul p.box) := by
  let b := high M s m A
  have l (i) (j) : word ((b i).term j) = A i := Batch.word_term ..
  have e : b.use = A := Batch.use_word ..
  have c : b.Clean s.U := .of_forall fun i j => by rw [l]; rfl
  have fr : Fresh s.U b p.box := by unfold Fresh; rw [e]; exact f.disj
  have cat := c.cat hp.clean fr
  have s' := c.use_mul hp.clean
  rw [e] at s'
  refine ⟨⟨⟨_,a.width.plus_approach hp.approaches,?_⟩,(a.allowed.union hp.allowed).mono s',
    ((o.union hp.regular).mono s').spare⟩, w, ?_⟩
  · filter_upwards [cat,hp.term] with i u v ⟨j,k⟩
    refine ⟨(u j k).1,?_⟩
    rw [(u j k).2.2,Tokens.width_union (u j k).2.1, (v k).2,l]
  obtain ⟨r,v⟩ := hp.bound
  refine ⟨r,?_⟩
  filter_upwards [v,a.marked,a.gate,cat,f.before] with i h m' g u be
  refine ⟨fun _ => m i,fun ⟨j,k⟩ => ⟨?_,m'.2,g⟩,?_⟩
  · rw [(u j k).2.2,l]
    exact m'.1.union (fun z u => be z (p.box.subset_use i k u))
  rw [← Finset.sum_mul]
  change weight M (b.mul p.box) i * s.unit m i ≤ _
  rw [weight_mul,show weight M b i = _ from weight_word .., rank_reserve, mul_right_comm,
    inv_mul_cancel₀ (s.unit_pos m i).ne',one_mul]
  exact h

theorem high_swarm_box (M : Machine I) (a : Mark s x A m) (o : s.Open A) :
    Swarm s x ((high M s m A).mul (.unit M.N)) := by
  have w : s.F.White (x+0) := by rw [add_zero]; exact a.white
  rw [← add_zero x]
  refine high_swarm (p := (1 : Sheet M.N ℤ)) .one a o ?_ w
  change Fits s A m (Batch.use (.unit M.N))
  rw [Batch.use_unit]
  exact ⟨.of_forall fun _ => by simp, .of_forall fun _ => by simp [Kit.Before]⟩

variable {p : Lamps M}

def amplify (s : Station I) (m : I → Marker) {q}
    (r : Receipts M ((Batch.text M A).mul q)) :
    Receipts M ((high M s m A).mul q) :=
  fun i j => r i j

theorem amplify_ok {q} {r : Receipts M ((Batch.text M A).mul q)}
    (h : Receipts.Valid s.U r) (m : I → Marker) :
    Receipts.Valid s.U (amplify s m r) := h

theorem stitch_t {i : I} {t : Scalar (p i).C} (c : (p i).Compatible t)
    {A : Unit → Tokens} {X : Unit → M.N i} {z}
    (d : Dial M i z A X) (q) (w : (p i).eye.Power) :
    (d.seamStitch q w).Arrow (d.seamStitch q w) (fun _ => t.app _) (t.app _) := by
  unfold Dial.seamStitch
  refine (Lamp.coil_arrow ..).mpr fun j => ?_
  erw [← c]
  exact t.natural _

def tinted {p : Lamps M} (P S : Plate p) {a b} (f : Tape M a b)
    (t : Scalars p) (z : Batch M.N)
    (r : Receipts M (z.mul a)) (v : Receipts M (z.mul b)) (i : I) :=
  (p i).gap
    (((t i).app _).push
      (((p i).eye.map (M.fire i ((f.val i).wl (z i)))).push (P.claim r i)))
    (S.claim v i)

variable {a b : Batch M.N} {t : Scalars p}

theorem deamp (P S : Plate p) (f : Tape M a b)
    (r : Receipts M ((Batch.text M A).mul a)) (v : Receipts M ((Batch.text M A).mul b))
    (i : I) (l : (p i).Full) (c : (p i).Compatible (t i)) :
    tinted P S f t (high M s m A) (amplify s m r) (amplify s m v) i =
      tinted P S f t (.text M A) r v i / s.unit m i := by
  obtain ⟨w⟩ := l.runs
  let d := Spin.dial A (reserve M s m) i
  refine (l.mix_gap ((stitch_t (p:=p) c d _ w).push
    ((d.seamStitch_arrow w (f.val i)).push
      (d.seamStitch_cut P _ w l.bright (amplify s m r i))))
    (d.seamStitch_cut S _ w l.bright (amplify s m v i))).trans ?_
  erw [Fintype.sum_unique, rank_reserve, div_eq_mul_inv]
  rfl

theorem tint_push {X : ∀ i, (p i).C} {U V : ∀ i, Sb (X i)} (h : Subtle s p U V)
    (t : Scalars p) :
    Subtle s p (fun i => ((t i).app _).push (U i)) (fun i => ((t i).app _).push (V i)) :=
  squeeze_zero (fun _ => Lamp.gap_nonneg ..) (fun _ => Lamp.gap_push ..) h

variable {P S : Plate p} {y : Qty} (c : Compat s t) (rc : Reckons s p)
    (h : Tight s x y P P) (k : OrdLE s y (P.push t) S)
include c rc h k

theorem thin_tint (f : Tape M a b) {z} (ha : Swarm s x (z.mul a)) (hb : Swarm s y (z.mul b))
    {r v} (ur : Receipts.Valid s.U r) (uv : Receipts.Valid s.U v) :
    Tendsto (tinted P S f t z r v) s.U.f (𝓝 0) := by
  have d := rc hb uv
  let w : Tape M (z.mul a) (z.mul b) := fun i => (f.val i).wl (z i)
  exact (tint_push (h ha hb w r v ur uv) t).trans
    ((d.push P c).2.trans (d.order k))

omit h k in
theorem silvered {q : Sheet M.N D} (hq : FreeParcel s q) (l : ∀ i, (p i).Full)
    (z : Mark s x A m) (o : s.Open A) (fit : Fits s A m q.box.use)
    (w : s.F.White (x+q.tag.width))
    (h : Tight s x (x+q.tag.width) P P) (k : OrdLE s (x+q.tag.width) (P.push t) S)
    (f : Tape M (.unit M.N) q.box) {r v} (ur : Receipts.Valid s.U r)
    (uv : Receipts.Valid s.U v) :
    Tendsto (fun i => tinted P S f t (.text M A) r v i / s.unit m i) s.U.f (𝓝 0) :=
  (thin_tint c rc h k f (high_swarm_box M z o) (high_swarm hq z o fit w)
    (amplify_ok ur m) (amplify_ok uv m)).congr'
      (c.mono fun i d => deamp _ _ f r v i (l i) d)

end Tariff

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
