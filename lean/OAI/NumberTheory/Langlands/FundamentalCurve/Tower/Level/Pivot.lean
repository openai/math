module

import OAI.NumberTheory.Langlands.Bind
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Air
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Pad
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.DiffusePencil
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Page.Rise
import OAI.NumberTheory.Langlands.StrictPivot
import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Weaving
import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Back.Paint

/-!
# Paired steps promote pages
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith HeckeLFunctions Align
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
open Pairing ED Forms
variable [Division] [Algebra K0 B.k] [L.BenchKit] [L.Running]
open scoped BenchKit
variable {X Y : L.Spool} {d : Type} [Fintype d]

omit [Division] [Algebra K0 B.k] in
lemma back_crafted {a} (ha : a ∈ L.yBack.alg X) :
    X.Crafted X (fun z => KEnd.hom (a z)) := by
  obtain ⟨f,h,e⟩ := (mem_gridBack ..).mp ha
  refine ⟨fun x y => f ![x,y],?_,e⟩
  unfold Wires.Denoms.Admits Wires.Denoms.Binary
  have k (p : Fin 2 → L.Z) : ![p 0,p 1] = p := by funext i; fin_cases i <;> rfl
  simp only [k]
  exact h

@[expose] public def wrapSelf (Y : L.Spool) : Wrap Y.h.inB Y := .refl _

open Division

def paired (A : Diagram d L.H.B) (W : Width d) (x : d → GaussRat)
    {Z : L.H.B} (t : Mor Z Z) :=
  (A.map (sqS W x) ▷ₐ Z) + A.map (sqT W x) ⊗ₐ t

lemma nat_paired {s : Slate d X} {D} (h : s.Good D) {W} (x)
    (w : W ∈ D) (v : W + twice x ∈ D) {Z : L.H.B} (t : Mor Z Z) (z) :
    s.eval W z ▷ₐ Z ≫ₐ paired (s.air.slot z) W x t =
      paired s.base W x t ≫ₐ s.eval _ z ▷ₐ Z := by
  simp only [paired,Mor.seq_add,Mor.add_seq,tMap_seq_tMap,Mor.aid_seq,Mor.seq_aid,h.nat w v]

lemma Air.Good.pose {s : Air d X} (h : s.Good) (z) {W V} (a : Arrow W V) :
    ((s.g z).e W).hom ≫ₐ KEnd.hom (s.act z (s.p.eval a)) =
      L.H.gen.map ((s.slot z).map a) ≫ₐ ((s.g z).e V).hom := by
  have k : (s.g z).op a = KEnd.hom (s.act z (s.p.eval a)) := h.reads z a
  erw [← k,Gauge.op, ← Mor.seq_assoc,IsoA.hom_inv,Mor.aid_seq]

variable {t : Mor Y.h.inB Y.h.inB} [HaveDiffuse]

lemma Air.Good.pair {s : Air d X} (h : s.Good) (ht : t.Diffuse) (W x) :
    ∃ b : L.Z → IsoA (X.tensor Y).gen (X.tensor Y).gen,
      (X.tensor Y).Crafted _ (fun z => (b z).hom) ∧
      (X.tensor Y).Crafted _ (fun z => (b z).inv) ∧
      ∀ z, ((s.g z).e W).hom ▷ₐ Y.gen ≫ₐ (b z).hom =
        L.H.gen.map (paired (s.slot z) W x t) ≫ₐ ((s.g z).e (W + twice x)).hom ▷ₐ Y.gen := by
  obtain ⟨_,τ,f,T,p,d,w,r⟩ := h.paints.fresh valid_gridBack ht
  obtain ⟨u,e⟩ := fresh_pair d (s.p.coprime W x)
  refine ⟨fun z => KEnd.isoOf (τ z) u, back_crafted (p u.val),back_crafted (p (u⁻¹).val),
    fun z => ?_⟩
  change u.val = f _ + f _ * T at e
  rw [KEnd.isoOf_hom,e,map_add,map_mul,w,w,map_add,KEnd.hom_mul,r]
  change _ ≫ₐ ((KEnd.hom (s.act z _) ▷ₐ Y.gen) +
    ((X.gen ◁ₐ L.H.gen.map t) ≫ₐ KEnd.hom (s.act z _) ▷ₐ Y.gen)) = _
  erw [wl_seq_wr,paired,AF.map_add,gen_tensor,gen_tensor,AF.map_aid,Mor.seq_add,Mor.add_seq]
  simp only [tMap_seq_tMap,h.pose,Mor.aid_seq,Mor.seq_aid]
  erw [Mor.seq_aid]

variable [Laws] [PencilExtension.{0}]

public theorem Slate.Good.rises (hv : L.hScalar.Valid) {s : Slate d X} {D} (h : s.Good D)
    (ht : t.Diffuse) {W V} (k : Leads D W V) :
    ((s.page W).pad (wrapSelf Y)).Rises ((s.page V).pad (wrapSelf Y)) := by
  induction k with
  | refl => exact .refl _
  | trans _ _ i j => exact i.trans j
  | @step W x w v =>
    obtain ⟨b,bh,bi,e⟩ := h.air.pair ht W x
    refine Page.rises (u := paired s.base W x t)
      (v := fun z => paired (s.air.slot z) W x t)
      (nat_paired h x w v t) (fun z => ?_) b bh bi e
    obtain ⟨i,hi,p⟩ := (h.air.hor z).strict_pivot hv ht W x
    exact ⟨i,hi,p.symm⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
