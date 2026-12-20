module

public import OAI.NumberTheory.RankCircuits.Spectrum.Model
public import OAI.NumberTheory.RankCircuits.Config.Syntax
public import OAI.NumberTheory.RankCircuits.Place
public import OAI.NumberTheory.RankCircuits.Momentum.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NumberField Set
open scoped RealInnerProductSpace

variable {S : Scene} {K α : Type} [Field K]

namespace Sensor

/-- Tent profile relative to reference at h. -/
def tent (z : Sensor K α) (h r : ℝ) : ℝ :=
  min ((z.plus - h)*r - z.band.a*z.size)
      ((z.minus - h)*r + z.band.b*z.size)

def lo (z : Sensor K α) (h : ℝ) := z.band.a*z.size / (z.plus - h)

def hi (z : Sensor K α) (h : ℝ) := z.band.b*z.size / (h - z.minus)

end Sensor

namespace Spectrum

namespace Frame

variable (F : Frame S)

/-- Horizontal slab. -/
def slab (b : Band) : Set F.M := {k | k.fst ∈ Ioo b.a b.b}

@[simp] lemma mem_slab (b : Band) (k : F.M) :
    k ∈ F.slab b ↔ k.fst ∈ Ioo b.a b.b := Iff.rfl

@[simp] lemma inner_H (x : F.M) : ⟪F.H, x⟫ = x.fst := by
  simp [WithLp.prod_inner_apply, H, Scene.up]

lemma slab_eq (b : Band) : F.slab b = half (-F.H) (-b.a) ∩ half F.H b.b := by
  ext k; rw [mem_slab, mem_Ioo, mem_inter_iff, mem_half, mem_half,
    inner_neg_left, inner_H, neg_lt_neg_iff]

lemma H_ne_zero : F.H ≠ 0 :=
  fun h => (show (1 : ℝ) ≠ 0 from one_ne_zero) (congr_arg WithLp.fst h)

lemma site_H : F.site F.H = S.core 1 := F.apt.site_xy_zero 1
lemma site_neg_H : F.site (-F.H) = S.core (-1) := by
  convert F.apt.site_xy_zero (-1) using 2
  simp [H, Scene.up, Scene.xy, ← WithLp.toLp_neg]

lemma slab_tandem (G : Frame S) (b : Band) : Tandem true F G (F.slab b) (G.slab b) := by
  have c (F : Frame S) : IsCut univ (-F.H) (-b.a) :=
    ⟨.univ, neg_ne_zero.mpr F.H_ne_zero, fun _ => neg_ne_zero.mpr b.pos.ne'⟩
  have d (F : Frame S) : IsCut (univ ∩ half (-F.H) (-b.a)) F.H b.b :=
    ⟨(c F).left, F.H_ne_zero, fun _ => b.pos'.ne'⟩
  simpa only [slab_eq, univ_inter] using
    ((Tandem.univ (both := true)).cut (c F) (c G) (by rw [site_neg_H, site_neg_H])
      (by intro; rw [neg_neg, neg_neg, site_H, site_H])).cut (d F) (d G)
        (by rw [site_H, site_H]) (by intro; rw [site_neg_H, site_neg_H])

lemma slab_cell (b : Band) : IsCell (F.slab b) :=
  (slab_tandem F F b).cell

/-- A regular cell in a bounded positive horizontal slab. -/
structure Window (U : Set F.M) : Prop where
  cell : IsCell U
  bounded : ∃ b, U ⊆ F.slab b

lemma slab_window (b : Band) : F.Window (F.slab b) :=
  ⟨F.slab_cell b, b, subset_rfl⟩

open Momentum MeasureTheory

def mass (U : Set F.M) := (Λ F.M).real U
def moment (U : Set F.M) := ∫ k in U, k.fst ∂(Λ F.M)

end Frame

variable {L : Type}

/-- A test reads a word at the center requesting a valuation on U. -/
structure ATest (S : Scene) (L : Type) (α : Type) where
  F : Frame S
  U : Set F.M
  window : F.Window U
  center : ℝ
  word : Word S L α
  /-- Target is h + d * r. -/
  h : ℝ
  d : ℝ

/-- Valuation lower bound on U by g(vertical momentum). -/
def Meets
    (N : Word S L α → ℝ) (w : Word S L α) (F : Frame S)
    (U : Set F.M) (g : ℝ → ℝ) : Prop :=
  ∀ (V : Set F.M), V ⊆ U → ∀ (h : IsCell V) (b : ℝ), (∀ k ∈ V, b ≤ g k.fst) →
    N (w.cut F V h) ≤ Real.exp (-b)

namespace ATest

def Held (t : ATest S L α) (c : Config S K α) :=
  t.word.All (c.Holds (S.core t.center))

def shift (a : ℝ) (t : ATest S L α) : ATest S L α :=
  { t with center := t.center + a }

def pull {β : Type} (f : β → α) (t : ATest S L α) : ATest S L β :=
  { t with word := t.word.map f }

/-- Interpolation: all test data fixed except the two depths. -/
inductive Mix (t : ℝ) : Multiset (ATest S L α) → Multiset (ATest S L α) →
    Multiset (ATest S L α) → Prop where
  | refl (x) : Mix t x x x
  | add {x y z x' y' z'} : Mix t x y z → Mix t x' y' z' →
      Mix t (x+x') (y+y') (z+z')
  | test {F U W c w h₀ h₁ d₀ d₁} :
      Mix t {⟨F,U,W,c,w,h₀,d₀⟩} {⟨F,U,W,c,w,h₁,d₁⟩}
        {⟨F,U,W,c,w,(1-t)*h₀+t*h₁,(1-t)*d₀+t*d₁⟩}

end ATest

/-- Valid test context. -/
structure Valid (c : Config S K α) (ts : Multiset (ATest S L α)) : Prop where
  config : c.Valid
  held : ∀ t ∈ ts, t.Held c

end Spectrum
end OAI.NumberTheory.RankCircuits
