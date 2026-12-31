module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Batten
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Mult
public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionFire
public import OAI.NumberTheory.Langlands.LatticeModifications.Tints
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Dipping
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Buoy
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Cast
import OAI.NumberTheory.Langlands.LatticeModifications.MulLaw
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.TintRow
import OAI.NumberTheory.Langlands.LatticeModifications.GalleyBerth
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Burn

/-!
# Transport on singleton pairs

Because of unary drifts, in crossing a lens we may choose one Beat
of each mass pair. With singleton packets we can work directly at
term level before lifting to a packet; this makes kernel compatibility
after whiskering easier (we need no lens closedness).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge

/-!
## Batten multiplication for singleton packets
-/

section
open PIT
open scoped Ac

section

variable {B : Bench} {X Y X' Y' : B.N} {p : Lamp B} (h : p.Bright)
include h

lemma push_wr_split (g : Mor Y Y') (r : Mor Y' Y) (e : r ≫ₐ g = aid _)
    (U : p.Cut X) :
    (p.eval.map (X ◁ₐ g)).push (p.wr U Y) = p.wr U Y' := by
  apply le_antisymm (h.wr_natural ..)
  have a := (p.eval.map (X ◁ₐ g)).push_mono (h.wr_natural U r)
  rw [← Mor.seq_push, ← AF.map_seq, ← wl_seq, e, tMap_aid, AF.map_aid, Mor.aid_push] at a
  exact a

lemma batten_pair (f : Mor X X') (g : Mor Y Y') (r : Mor Y' Y) (e : r ≫ₐ g = aid _)
    (U : p.Cut X) :
    (p.eval.map (f ⊗ₐ g)).push (p.wr U Y) = p.wr ((p.eval.map f).push U) Y' := by
  rw [← wr_seq_wl, AF.map_seq, Mor.seq_push, ← p.eye.active.wr_passive, ← h.wr_push]
  exact push_wr_split h g r e _

end

variable {I : Type} {M : Machine I} {i : I} (s t : Pkt (M.N i) PIT.Grade)

lemma one_knot {p : Lamp (M.bench i)} (h : p.Bright)
    (k : s.idx) (l : t.idx) (hs : ∀ j, j = k) (ht : ∀ j, j = l)
    (U : p.Cut (M.wire i s)) :
    (p.eval.map (M.into i (s.mul t) (k,l))).push
      ((p.eval.map ((M.R i).knot (s.term k) (t.term l))).push
        (p.wr ((p.eval.map (M.off i s k)).push U) _)) =
      batten p (M.mult i s t) U := by
  have tot := M.wire_total i (s.mul t)
  rw [Finset.sum_eq_single_of_mem (show (s.mul t).idx from (k,l)) (Finset.mem_univ _) (by
    rintro ⟨j,n⟩ _ h
    exact (h (Prod.ext (hs j) (ht n))).elim)] at tot
  erw [← batten_pair h _ _ _ (M.into_off i t l) U]
  erw [← Mor.seq_push, ← AF.map_seq, ← Mor.seq_push, ← AF.map_seq,
      ← Mor.seq_assoc, ← M.mult_off,
      Mor.seq_assoc, tot, Mor.seq_aid]
  rfl

end

/-!
## Paint through a singleton knot

No closedness of the Lens. Instead of crossing the entire value of
the packet, cross its only term. `one_knot` says multiplication on
the packet is multiplication there.
-/

section
open PIT Filter
open scoped Ac

variable [Serre.Available.{0}]
variable {I J : Type} {M : Machine I} {N : Machine J} {i : I}
variable {U : UFrame J} {p : Lamp (M.bench i)} {q : Lamps N}
variable {L : Lens p.eye U (fun j => (q j).eye)}

lemma knot_tint (C : L.Grade (M.R i) N.R)
    (hp : p.Good) (hq : ∀ j, (q j).Good)
    (s t : L.Pkt PIT.Grade) (k : s.idx) (l : t.idx)
    (hs : ∀ n, n = k) (ht : ∀ n, n = l)
    {A : p.Cut (M.wire i s.left)} {B : ∀ j, (q j).Cut (N.wire j (s.right j))}
    (h : (C.clasp s).Tints A B) :
    (C.clasp (s.mul t)).Tints (batten p (M.mult i s.left t.left) A)
      (fun j => batten (q j) (N.mult j (s.right j) (t.right j)) (B j)) := by
  have e := L.scales.exact
  have r := Row.of_tints hp (.of_forall hq) (h.push (C.clasp_off s k) e)
  have a := (r.wr (C.value (t.term l))).push
    ((L.pas_iff_clasp ..).mp (C.pas_knot (s.term k) (t.term l))) e
  rw [← one_knot s.left t.left hp.bright k l hs ht A]
  exact (a.push (C.clasp_into (s.mul t) (k,l)) e).congr
    (.of_forall fun j => one_knot (s.right j) (t.right j) (hq j).bright k l hs ht (B j))

end

/-!
## Singleton strips admit dipping
-/

section
open PIT Emission Emission.Projector Filter
open scoped Ac

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable {P : Projector x y b} {u : P.Band}
variable {X Y : Batch x.M.N} {X' Y' : Batch y.M.N}

open Cuisine Cuisine.Tide

omit [Serre.Available] in
private lemma knot_congr {M : Machine I} {i : I} (p : Lamp (M.bench i))
    {s t s' t' : Pkt (M.N i) PIT.Grade}
    {m : p.Cut (M.wire i s)} {n : p.Cut (M.wire i s')}
    (hs : s = s') (ht : t = t') (e : m ≍ n) :
    batten p (M.mult i s t) m ≍ batten p (M.mult i s' t') n := by
  cases hs
  cases ht
  cases eq_of_heq e
  rfl

variable (g : ∀ i, (x.v.lamp i).Good) (h : ∀ j, (y.v.lamp j).Good)
include g h

lemma single_dip (s : Strip u X X') (t : Strip u Y Y')
    (hs : ∀ i h, ∃ k : (s.pkt i h).idx, ∀ n, n = k)
    (ht : ∀ i h, ∃ k : (t.pkt i h).idx, ∀ n, n = k) : Dipping s t := by
  intro m n hm
  unfold Strip.Tints at hm ⊢
  filter_upwards [hm] with i f hi
  obtain ⟨a,d,e,l,r⟩ := f hi
  obtain ⟨k,hk⟩ := hs i hi
  obtain ⟨j,hj⟩ := ht i hi
  refine ⟨_, _, knot_tint (u.foot i hi).grade (g i) h
    (s.pkt i hi) (t.pkt i hi) k j hk hj e, ?_, ?_⟩
  · exact knot_congr (x.v.lamp i) (s.left i hi) (t.left i hi) l
  · filter_upwards [r, s.right i hi, t.right i hi] with w e l r
    exact knot_congr (y.v.lamp w) l r e

lemma buoy_dip (u : P.Band) (A B : Buoy I K) :
    Dipping (A.strip u) (B.strip u) := by
  apply single_dip g h <;> exact fun _ _ => ⟨(), fun _ => rfl⟩

end

/-!
## PG along a projection
-/

section
open PIT Emission Emission.Projector Filter
open scoped Ac

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable {P : Projector x y b} {u : P.Band}
variable {X Y : Batch x.M.N} {X' Y' : Batch y.M.N}

open Cuisine Cuisine.Tide Supply

variable (h : P.Plugged)
include h

lemma cast_strip (s : Strip u X X') (f : (plank x.U x.v.lamp).ok (glow x.v.lamp X)) :
    Cast b.base x.U y.U x.v.lamp y.v.lamp X X' where
  code := (shadow s).same.mono fun _ e => e.subset
  fits := (s.place h).ok' f
  length := strip_len h s f

variable {Z : Type} {r : Recipe x.U x.v.lamp Z} {r' : Recipe y.U y.v.lamp Z}
variable {w : Qty → Prop} {S T : Finset ℕ} {p q : Qty} {z : Z} {t δ : ℝ}

theorem PG.dip
    (j : Jacquard x S T p q) (k : Jacquard y S T p q)
    (g : ∀ i, (x.v.lamp i).Good) (g' : ∀ i, (y.v.lamp i).Good)
    (d : Drifts x.hedge.st r S T p q)
    (f : Follow x.hedge.st y.hedge.st b.base)
    (c : Cross h w r r') (wide : w (p+q))
    (pg : PG y.hedge.st r' z S T p q t δ) :
    PG x.hedge.st r z S T p q t δ := by
  refine PG.via j.fabric d ?_
  intro a b' ha hb
  obtain ⟨A,B,n⟩ := j.duets a b' ha hb
  have e := n.beat
  refine ⟨_, _, e, ?_⟩
  let u : P.Band := ⟨_, fun _ => id, h.whole⟩
  let l := A.strip u
  let v := B.strip u
  have lined := e.lined j.fabric
  have e' := castBeat j k f e (cast_strip h l lined.fit) (cast_strip h v lined.fitY)
    (cast_strip h (l.mul v) lined.fitZ)
  have phys := pg (mul_pos ha (j.rateX_pos k)) (mul_pos hb (j.rateY_pos k)) e'
  obtain ⟨_,_,_,s⟩ := e.both
  exact Physical.back_dip h (buoy_dip g g' u A B) lined
    (c (l.mul v) wide s lined.fitZ z) phys

end

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
