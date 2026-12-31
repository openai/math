module

import OAI.NumberTheory.Langlands.LatticeModifications.SparkGap
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.SalaryKit
public import OAI.NumberTheory.Langlands.LatticeModifications.Fire.ArcGap

/-!
# Exactness consequence

Measuring Koszul gaps of evaluated shelves.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Cube Fire Filter
open scoped Ac

variable {n : ℕ}

namespace Palet
variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
    (G : Palet N C)
    {X : Vtx n → N} (e : ∀ s t, Edge s t → Mor (X s) (X t))
    (A B : ∀ s, G.Cut (X s))

def floorCut (k) := G.block (fun s : Layer n k => A s)

def pit (k) := G.cost (G.floorCut A k) (diff X e k) (G.floorCut B (k+1))

lemma floorLamp (k) :
    (align G.ev X k).hom.push (G.floorCut A k) = layerCut _ A k :=
  G.prod_block _

lemma lamp_lag (k) :
    lag (len C) (layerCut _ A k) (layerCut _ B k) =
      lag (len C) (G.floorCut A k) (G.floorCut B k) := by
  rw [← G.floorLamp A,← G.floorLamp B]
  unfold lag
  rw [← Mor.push_sup]
  simp only [(len C).sb_push_monic (align G.ev X k).hom_monic]

lemma lamp_arc (k) :
    arc (len C) (lamp G.ev e) A B k = G.pit e A B k := by
  rw [arc, ← G.floorLamp A,← G.floorLamp B, ← Mor.seq_push, ← align_diff,Mor.seq_push]
  unfold lag
  rw [← Mor.push_sup]
  simp only [(len C).sb_push_monic (align G.ev X (k+1)).hom_monic]
  rfl

lemma lamp_bound {k} (h : Round e k) :
    len C (gap _ (lamp G.ev e) A B k) +
        (G.pit e A B k + if k = 0 then 0 else G.pit e A B (k-1)) ≤
      lag (len C) (G.floorCut A k) (G.floorCut B k) +
        G.pit e B B k + if k = 0 then 0 else G.pit e A A (k-1) := by
  have b := bound (len C) (lamp G.ev e) A B (k := k)
    fun z => align_sq G.ev e (h z)
  simp only [arcIn,G.lamp_arc,G.lamp_lag] at b
  exact b

end Palet

namespace Pillar

variable {I : Type} {U : UFrame I} {H : I → Studio} {Y : Yard} {T : Tile Y n}

namespace Canal
variable (c : Cash U) (D : Canal H n)

abbrev Paths := ∀ i s t, Edge s t → Mor (D.X s i) (D.X t i)

def aligned (e : D.Paths) :=
  ∀ i s t, D.d t s i = inc s t (e i s t)

def grime (e : D.Paths) (A B : D.Pool) (k) (i : I) :=
  gap _ (lamp (H i).g.ev (e i)) (fun s => A s i) (fun s => B s i) k

def localRate (e : D.Paths) (A B : D.Pool) (k) (i : I) :=
  (H i).g.pit (e i) (fun s => A s i) (fun s => B s i) k

def lagAt (A B : D.Pool) (k) (i : I) :=
  lag (len (H i).C) (D.stack k A i) (D.stack k B i)

variable {D} {e : D.Paths}

lemma rate_exch (u : D.aligned e) (k) (A B : D.Pool) :
    c.exch (D.localRate e A B k) = D.rate c k A B := by
  apply c.exch_eq; exact Eventually.of_forall fun i => by
    have t : D.turn k i = diff _ (e i) k := by
      simp only [turn,weir,u i,diff]
    rw [t]
    rfl

lemma grime_bound (u : D.aligned e) {k} (h : ∀ᶠ i in U.f, Round (e i) k)
    (A B : D.Pool) :
    c.exch (fun i => len _ (D.grime e A B k i)) + D.flow c k A B ≤
      c.gap (D.stack k A) (D.stack k B) + D.rate c k B B +
        if k = 0 then 0 else D.rate c (k-1) A A := by
  have l : c.exch (D.lagAt A B k) = c.gap (D.stack k A) (D.stack k B) :=
    c.exch_drop ..
  simp only [flow,← rate_exch c u,← l]
  by_cases z : k = 0
  · rw [ite_eq_left z,ite_eq_left z,← c.exch_zero]
    simp only [← c.exch_add]
    exact c.exch_le (h.mono fun i hi => by
      have b := (H i).g.lamp_bound _ (fun s => A s i) (fun s => B s i) hi
      rw [ite_eq_left z,ite_eq_left z] at b
      exact b)
  · rw [ite_eq_right z,ite_eq_right z]
    simp only [← c.exch_add]
    exact c.exch_le (h.mono fun i hi => by
      have b := (H i).g.lamp_bound _ (fun s => A s i) (fun s => B s i) hi
      rw [ite_eq_right z,ite_eq_right z] at b
      exact b)

lemma Pumps.clean {c : Cash U} {S : D.Books Y}
    (p : D.Pumps c T S) {k} (hk : T.At k)
    (low : U.stdHom (T.W * mass T k) ≤ D.meter c T S k)
    (u : D.aligned e) (h : ∀ᶠ i in U.f, Round (e i) k) :
    c.pays (fun i =>
      len _ (D.grime e (fun s => S s (T.a s)) (D.mark T S T.W) k i)) 0 := by
  have ha : D.mark T S 0 = fun s => S s (T.a s) := by
    funext s
    rw [mark, show addC (T.a s) 0 = T.a s from funext fun _ => add_zero _]
  rw [← ha,c.pays_iff,U.std_zero]
  apply le_antisymm _ (c.exch_nonneg (Eventually.of_forall fun i => (len _).nonneg _))
  apply nonpos_of_add_le_left
  apply (grime_bound c u h _ _).trans
  have ok : T.lo ≤ k := le_trans hk (Nat.sub_le ..)
  rw [p.zero ok p.tile.width.le le_rfl,p.zero hk le_rfl p.tile.width.le,ite_self,add_zero,add_zero]
  apply le_trans _ low
  rw [mass,Finset.mul_sum,map_sum,stack,stack,c.line_gap,ha]
  exact Finset.sum_le_sum fun s _ =>
    ((p.book s (layer ok s)).strip p.tile.width
      (Yard.seed (p.tile.room _ (layer ok s)) p.tile.width)).le

end Canal

namespace Session

universe v

lemma Ready.clean {Y : Yard.{v}} {T : Tile Y n} {A : Session H T} {c : Cash U}
    [Kit.{v}] (p : A.Ready c) {r : A.Mixing} (act : A.Active U r A.x)
    {k} (hk : T.At k) (sq : ∀ᶠ i in U.f, Round (A.edge r i) k) :
    c.pays (fun i => len _ (gap _ (lamp (H i).g.ev (A.edge r i))
      (fun s => A.lit r i s (T.a s))
      (fun s => A.lit r i s (addC (T.a s) T.W)) k)) 0 := by
  apply (p.pumps act).clean hk _ _ sq
  · have low := Kit.won p r act k hk
    rw [meter_eq]
    rw [budget_iff,c.min_iff] at low
    exact low
  · exact fun _ _ _ => rfl

end Session


/-! Static cube estimate. -/

namespace Canal
variable {c : Cash U} (X : Wire H)

def still (n : ℕ) : Canal H n where
  X _ := X
  d t s _ := inc s t (fun _ => aid _)

variable {X}
variable {z : Y.Shape} {S : Shelf H Y X} (g : OpenBook Y c z S)

include g

lemma still_pumps (p : T.Coherent)
    (axis : ∀ j, T.axis j = none) (shape : ∀ s, T.Has s → T.z s = z) :
    (still X n).Pumps c T (fun _ => S) where
  tile := p
  sparse := fun ne => funext fun _ => inc_zero ne _
  book s hs := by rw [shape s hs]; exact g
  carry _ _ he := by rw [axis] at he; contradiction
  earn _ _ he := by rw [axis] at he; contradiction
  static {s t j a b} st _ _ _ _ := by
    let f : Port H X X := fun _ => aid _
    have e : (still X n).d t s = sign s t • f := funext fun _ => inc_edge st.edge _
    change c.cost (S a) _ (S b) = c.gap (S a) (S b)
    rw [e]
    rw [c.cost_sign _ _ _ _ st.edge.sign_sq,c.cost_forward]
    exact congrArg (fun v => c.gap v _) (funext fun i => (H i).g.map_aid _)

lemma still_clean (p : T.Pairable)
    (axis : ∀ j, T.axis j = none) (shape : ∀ s, T.Has s → T.z s = z) {k} (hk : T.At k) :
    c.pays (fun i => len _ (gap (fun _ => (H i).g.ev (X i)) (fun _ _ _ => aid _)
      (fun s => S (T.a s) i) (fun s => S (addC (T.a s) T.W) i) k)) 0 := by
  let e : (still X n).Paths := fun _ _ _ _ => aid _
  have m : U.std (T.W * mass T k) ≤ (still X n).meter c T (fun _ => S) k := by
    apply raises _ p hk
    intro b ax y v
    have a j : ax j = none := by
      have h := v j
      rw [axis] at h
      cases u : ax j <;> rw [u] at h
      contradiction
    exact ⟨_,_,still_pumps g y a shape,le_rfl⟩
  have sq i : Round (e i) k := fun _ =>
    sq_layer _ _ (fun _ _ _ _ _ _ => rfl)
  have t := (still_pumps g p.toCoherent axis shape).clean hk m
    (fun _ _ _ => rfl) (Eventually.of_forall sq)
  unfold grime lamp at t
  simpa only [e,AF.map_aid,mark,still] using t

end Canal
end Pillar
end OAI.NumberTheory.Langlands.LatticeModifications
