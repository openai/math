module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Probe
public import OAI.NumberTheory.Langlands.Cloud.Zoom

/-! Film and probe shorthands for width projections. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat.Film
open scoped Ac

variable {b : Bench} {C D : Heart} {e : b.Eye C} {d : Medium b.A}
variable (v : Film e d D) {X Y Z : b.N}

def pmMiss (f : Mor X Y) (p q) :=
  gap (v.wash Y q) ((v.sp (b.F.map f)).push (v.wash X p))

lemma pmMiss_cost (f : Mor X Y) (i : IsoA Y Z)
    (h : d.ok (b.F.map f)) (k : d.admits (b.F.iso i))
    {g : Mor X Z} (hg : g = f ≫ₐ i.hom) (p)
    {q r} (hr : (e.eval.map i.hom).push q = r) :
    v.pmMiss g p r ≤ v.pmMiss f p q := by
  subst g r
  unfold pmMiss
  rw [b.F.map_seq, v.seq h (show d.ok (b.F.map i.hom) from k.1), Mor.seq_push]
  have t : (v.sp (b.F.map i.hom)).push (v.wash Y q) =
      v.wash Z ((e.eval.map i.hom).push q) := v.iso_push k q
  rw [← t]
  exact Mor.gap_push ..

end OAI.NumberTheory.Langlands.LatticeModifications.Coat.Film

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Probe

open LatticeModifications Place Cloud Display Yard
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} {p : Nat.Primes} [QLinear B.N]
variable {m : Actual B p} {t : Timbral m} {v : t.Valid}
variable {a : Band (chart p)} {c : Cabin} {L : Lens}
variable (s : t.Probe v a c L)

attribute [local irreducible] Display.Rig.actor

variable {l g : {x : ℝ // 0 < x}} (w : l ≤ g)
variable {X Y : (t.root a c).armor.B.N}

abbrev pmLower (X : (t.root a c).armor.B.N) := L.A.pmDown (X := s.F X) w

lemma pmLower_push (f : (t.root a c).armor.B.Arr X Y)
    (hl : (t.medium v a c l).ok f) (hg : (t.medium v a c g).ok f) (q) :
    s.pmLower w Y (((s.film g).sp f).push q) = ((s.film l).sp f).push (s.pmLower w X q) := by
  apply pmDown_push
  have h := (s.rel hg).res (show l.val ≤ g.val from w)
  erw [Wires.res_coeff] at h
  erw [(s.rel hl).unique h]
  exact (L.A.W.down_res _ _).symm

abbrev pmWave (w : {x : ℝ // 0 < x}) (X) := (s.film w).wash X

def pmLeak (X : (t.root a c).armor.B.N) (ql qg) :=
  gap (s.pmWave l X ql) (s.pmLower w X (s.pmWave g X qg))

lemma pmLeak_lift (j k p)
    (hp : p ≤ j)
    (eq : (t.actor a c).op.pmDown (X := X) w k = j) :
    s.pmLeak w X p (k ⊓ (t.actor a c).op.pmBack (X := X) w p) ≤
      s.pmLeak w X j k := by
  subst j
  exact s.readout.tint_deficit (X := X) w k hp

lemma pmLeak_push (f : Mor X Y)
    (hl : (t.medium v a c l).ok ((t.root a c).armor.B.F.map f))
    (hg : (t.medium v a c g).ok ((t.root a c).armor.B.F.map f))
    (p q r) :
    gap (s.pmWave l Y r) (s.pmLower w Y
      (((s.film g).sp ((t.root a c).armor.B.F.map f)).push (s.pmWave g X q))) ≤
        (s.film l).pmMiss f p r + s.pmLeak w X p q := by
  rw [s.pmLower_push w _ hl hg]
  exact (gap_triangle _ _ _).trans (add_le_add le_rfl (Mor.gap_push ..))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Probe
