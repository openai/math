module

public import OAI.NumberTheory.Langlands.ULPlan.Sub
public import OAI.NumberTheory.Langlands.RevenueAcross
public import OAI.NumberTheory.Langlands.CubeGap
import OAI.NumberTheory.Langlands.Length.EGap
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Layers

/-!
# Subtitles for a screening

Low algebra for Primetime. Era category C sent to a measured outer
ultralimit of row categories D. `Title X x` to match objects, intertitle
`Line` for an arrow and `Glyph` for subobjects. Transfer through PP operations:
rank, incidence and Koszul gaps. No diamond needed here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

set_option autoImplicit false

open Filter
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {C : Ac.{0}} {D : I → Ac.{0}}
  [Abel C] [Measured C] [∀ i, Abel (D i)] [∀ i, Measured (D i)] [Serre.Available.{0}]

/-- Era→row representation; no assumption on subobject coverage here. -/
structure Screen (U : UFrame I) (C : Ac.{0}) (D : I → Ac.{0})
    [Abel C] [Measured C] [∀ i, Abel (D i)] [∀ i, Measured (D i)] where
  af : AF C (U.ranked D).cat
  scales : af.Scales 1

/-- Subtitle for one represented object. -/
structure Title (p : Screen U C D) (X : C) (x : ∀ i, D i) where
  ok : (U.ranked D).ok x
  iso : IsoA (p.af X) ((U.ranked D).obj x ok)

variable {p : Screen U C D} {X Y : C} {x y : ∀ i, D i}

namespace Title

variable (a : Title p X x) (b : Title p Y y)

@[instance_reducible]
def aggregate := (U.ranked D).obj x a.ok

def Glyph (S : Sb X) (s : ∀ i, Sb (x i)) :=
  p.af.atSub a.iso S = (U.ranked D).sub a.aggregate s

def Line (f : Mor X Y) (g : ∀ i, Mor (x i) (y i)) :=
  p.af.atMor a.iso b.iso f = (U.ranked D).map a.aggregate b.aggregate g

theorem bot : a.Glyph ⊥ (fun _ => ⊥) := by
  unfold Glyph
  rw [AF.atSub_bot, ULPlan.sub_bot]

theorem choose_glyph (sat : p.af.SaturatedEmbedding) (s : ∀ i, Sb (x i)) :
    ∃ S, a.Glyph S s :=
  sat.atSub_surj a.iso _

variable {a b} {S T : Sb X} {s t : ∀ i, Sb (x i)}

theorem Glyph.cost (hs : a.Glyph S s) :
    Tendsto (fun i => (len _).sb (s i)) U.f (𝓝 ((len _).sb S)) := by
  rw [← p.scales.sb_atSub a.iso S, hs]
  exact (U.ranked_transfers D).sb a.aggregate s

theorem Glyph.le (hs : a.Glyph S s) (ht : a.Glyph T t)
    (h : ∀ᶠ i in U.f, s i ≤ t i) : S ≤ T := by
  rw [← p.scales.faithful_one.atSub_le_iff a.iso, hs, ht]
  exact (U.ranked D).sub_mono_ae a.aggregate h

theorem Glyph.le_of_spill (hs : a.Glyph S s) (ht : a.Glyph T t)
    (h : Tendsto (fun i => len _ ((s i).defect (t i))) U.f (𝓝 0)) :
    S ≤ T := by
  rw [← p.scales.faithful_one.atSub_le_iff a.iso, hs, ht, ULPlan.sub_le_iff]
  have h' := (ENNReal.continuous_ofReal.tendsto 0).comp h
  rw [ENNReal.ofReal_zero] at h'
  simp only [Length.eGap_eq_sb]
  exact h'

theorem Line.push {f : Mor X Y} {g : ∀ i, Mor (x i) (y i)}
    (hf : a.Line b f g) (hs : a.Glyph S s) :
    b.Glyph (f.push S) (fun i => (g i).push (s i)) := by
  unfold Glyph
  rw [p.scales.exact.atSub_push a.iso b.iso, hs, hf]
  exact ((U.ranked D).sub_push a.aggregate b.aggregate g s).symm

end Title

open PIT Cube

variable {n : ℕ}

private theorem reel_gap (Y : Vtx n → (U.ranked D).cat)
    (e : ∀ v w, Edge v w → ∀ i, Mor ((Y v).rep i) ((Y w).rep i))
    (S T : ∀ v i, Sb ((Y v).rep i)) (k : ℕ) :
    Tendsto
      (fun i => len (D i) (Cube.gap (fun v => (Y v).rep i)
        (fun v w r => e v w r i) (fun v => S v i) (fun v => T v i) k)) U.f
      (𝓝 (len _ (Cube.gap Y (fun v w r => (U.ranked D).map (Y v) (Y w) (e v w r))
        (fun v => (U.ranked D).sub (Y v) (S v)) (fun v => (U.ranked D).sub (Y v) (T v)) k))) := by
  -- PP expression already on the level of admissible sequences
  let P := U.ranked D
  let B (v) := P.repr (Y v)
  let d (v w) (r) := P.raw (Y v) (Y w) (e v w r)
  let s (v) := P.rawSub (Y v) (S v)
  let t (v) := P.rawSub (Y v) (T v)
  let G := Cube.gap B d s t k
  have h := (len _).iso (Fuse.af_gap_iso P.q_exact B d s t k).some

  have tr := U.ranked_transfers D (P.q G)
  rw [h] at tr
  refine tr.congr (fun i => ?_)
  have a := (len _).iso (Fuse.af_gap_iso (P.eval_exact i) B d s t k).some
  simp only [s, t, ULPlan.eval_rawSub] at a
  exact a

section

variable {X : Vtx n → C} {x : Vtx n → ∀ i, D i}
  {f : ∀ v w, Edge v w → Mor (X v) (X w)}
  {g : ∀ v w, Edge v w → ∀ i, Mor (x v i) (x w i)}
  {S T : ∀ v, Sb (X v)} {s t : ∀ v i, Sb (x v i)}

theorem gap_cost (a : ∀ v, Title p (X v) (x v))
    (line : ∀ v w e, (a v).Line (a w) (f v w e) (g v w e))
    (hi : ∀ v, (a v).Glyph (S v) (s v)) (lo : ∀ v, (a v).Glyph (T v) (t v)) (k : ℕ) :
    Tendsto (fun i => len (D i) (Cube.gap (fun v => x v i)
      (fun v w e => g v w e i) (fun v => s v i) (fun v => t v i) k)) U.f
      (𝓝 (len _ (Cube.gap X f S T k))) := by
  let F := Fuse.single p.scales.exact
  let seam (v) : F.Seam (fun _ => X v) (a v).aggregate := ⟨(a v).iso⟩
  let up (v) (R : ∀ i, Sb (x v i)) := (U.ranked D).sub (a v).aggregate R
  let edge (v w) (e) := (U.ranked D).map (a v).aggregate (a w).aggregate (g v w e)
  have cut v {R r} (h : (a v).Glyph R r) :
      (seam v).Cut (fun _ => R) (up v r) := by
    unfold Fuse.Seam.Cut Fuse.Seam.cut
    simp only [F, Fuse.single_cut]
    exact h
  have e := Fuse.Seam.gap_iso
    (X := fun _ => X) (E := fun _ => f)
    (H := fun _ => S) (L := fun _ => T)
    (h := fun v => up v (s v)) (l := fun v => up v (t v)) (e := edge)
    seam (fun v w r => line v w r)
    (fun v => cut v (hi v)) (fun v => cut v (lo v)) k
  have move : len _ (p.af (Cube.gap X f S T k)) = _ := (len _).iso e.some
  rw [p.scales.len_mul, one_mul] at move
  rw [move]
  exact reel_gap (fun v => (a v).aggregate) g s t k

theorem clears (a : ∀ v, Title p (X v) (x v))
    (line : ∀ v w e, (a v).Line (a w) (f v w e) (g v w e))
    (hi : ∀ v, (a v).Glyph (S v) (s v)) (lo : ∀ v, (a v).Glyph (T v) (t v)) (k : ℕ)
    (zero : Tendsto (fun i => len (D i) (Cube.gap (fun v => x v i)
      (fun v w e => g v w e i) (fun v => s v i) (fun v => t v i) k)) U.f (𝓝 0)) :
    demand X f S T k ≤ supply X f S T k := by
  have q := tendsto_nhds_unique (gap_cost a line hi lo k) zero
  exact (LayerTest.iff_gap k).mpr ((len_faithful _).eq_zero.mp q)

end

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
