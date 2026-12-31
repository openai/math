module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.World
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.Bipro
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
`Mobile`: negligible change in site prices along a vertical arrow
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace Fog

open Filter
open scoped Ac Topology

variable {I : Type} (g : Fog I)

abbrev Thin (X : ∀ i, g.C i) : Prop :=
  Tendsto (g.cost X) g.U.f (𝓝 0)

variable {X Y Z : ∀ i, g.C i}

abbrev Blur (U V : ∀ i, Sb (X i)) : Prop :=
  g.Thin fun i => (U i).defect (V i)

abbrev Transparent (f : ∀ i, Mor (X i) (Y i)) : Prop :=
  (g.Thin fun i => (f i).ker.obj) ∧ (g.Thin fun i => (f i).range.quot)

structure Mobile (f : ∀ i, Mor (X i) (Y i))
    (U : ∀ i, Sb (X i)) (V : ∀ i, Sb (Y i)) : Prop where
  clear : g.Transparent f
  forward : g.Blur (fun i => (f i).push (U i)) V
  backward : g.Blur V (fun i => (f i).push (U i))

variable [Serre.Available.{0}]

theorem transparent_iff (f : ∀ i, Mor (X i) (Y i)) :
    g.Transparent f ↔ (g.fuse.map f).IsIso := by
  rw [Transparent, Thin, Thin, ← map_monic_iff, ← map_epic_iff]
  exact ⟨fun ⟨m,e⟩ => m.isIso e,fun h => ⟨h.monic,h.epic⟩⟩

theorem blur_iff (U V : ∀ i, Sb (X i)) :
    g.Blur U V ↔ g.fuse.cut U ≤ g.fuse.cut V :=
  (cut_le ..).symm

theorem mobile_iff (f : ∀ i, Mor (X i) (Y i))
    (U : ∀ i, Sb (X i)) (V : ∀ i, Sb (Y i)) :
    g.Mobile f U V ↔ (g.fuse.map f).IsIso ∧
      (g.fuse.map f).push (g.fuse.cut U) = g.fuse.cut V := by
  rw [← transparent_iff, ← Fuse.cut_push, le_antisymm_iff, ← blur_iff, ← blur_iff]
  exact ⟨fun h => ⟨h.clear,h.forward,h.backward⟩,fun ⟨c,f,b⟩ => ⟨c,f,b⟩⟩

variable {g} {f : ∀ i, Mor (X i) (Y i)}

theorem Mobile.seq {k : ∀ i, Mor (Y i) (Z i)} {U V W}
    (s : g.Mobile f U V) (t : g.Mobile k V W) :
    g.Mobile (fun i => f i ≫ₐ k i) U W := by
  rw [mobile_iff] at *
  rw [Fuse.map_seq,Mor.seq_push,s.2,t.2]
  exact ⟨s.1.seq t.1,rfl⟩

def Transparent.seam (h : g.Transparent f) :
    g.fuse.Seam X (g.fuse.obj Y) :=
  ⟨((g.transparent_iff _).mp h).iso⟩

theorem Mobile.cut {U V} (h : g.Mobile f U V) :
    h.clear.seam.Cut U (g.fuse.cut V) :=
  ((mobile_iff ..).mp h).2

private theorem clear_cut {U V} (h : g.Transparent f)
    (u : h.seam.Cut U (g.fuse.cut V)) : g.Mobile f U V :=
  (mobile_iff ..).mpr ⟨(transparent_iff ..).mp h,u⟩

theorem Mobile.inf {U V U' V'} (u : g.Mobile f U V) (v : g.Mobile f U' V') :
    g.Mobile f (fun i => U i ⊓ U' i) (fun i => V i ⊓ V' i) := by
  apply clear_cut u.clear
  rw [Fuse.cut_inf]; exact u.cut.inf v.cut

theorem Mobile.sup {U V U' V'} (u : g.Mobile f U V) (v : g.Mobile f U' V') :
    g.Mobile f (fun i => U i ⊔ U' i) (fun i => V i ⊔ V' i) := by
  apply clear_cut u.clear
  rw [Fuse.cut_sup]; exact u.cut.sup v.cut

theorem Mobile.blur {U V U' V'} (u : g.Mobile f U V) (v : g.Mobile f U' V') :
    g.Blur U U' ↔ g.Blur V V' := by
  rw [mobile_iff] at u v
  rw [blur_iff,blur_iff,← u.2,← v.2,Mor.push_le_iff,u.1.monic.pull_push]

variable {W : ∀ i, g.C i} {k : ∀ i, Mor (Z i) (W i)}
    {a : ∀ i, Mor (X i) (Z i)} {b : ∀ i, Mor (Y i) (W i)}

theorem Transparent.comm (x : g.Transparent f) (z : g.Transparent k)
    (e : ∀ᶠ i in g.U.f, a i ≫ₐ k i = f i ≫ₐ b i) :
    x.seam.Arrow z.seam a (g.fuse.map b) := by
  apply Fuse.Seam.arrow_iff.mpr
  change g.fuse.map a ≫ₐ g.fuse.map k = g.fuse.map f ≫ₐ g.fuse.map b
  rw [← Fuse.map_seq,← Fuse.map_seq]
  exact g.map_congr e

theorem Mobile.push {U V} (u : g.Mobile f U V) (h : g.Transparent k)
    (e : ∀ᶠ i in g.U.f, a i ≫ₐ k i = f i ≫ₐ b i) :
    g.Mobile k (fun i => (a i).push (U i)) (fun i => (b i).push (V i)) := by
  apply clear_cut h
  rw [Fuse.cut_push]
  exact (u.clear.comm h e).push u.cut

theorem Mobile.pull {U V} (u : g.Mobile k U V) (h : g.Transparent f)
    (e : ∀ᶠ i in g.U.f, a i ≫ₐ k i = f i ≫ₐ b i) :
    g.Mobile f (fun i => (a i).pull (U i)) (fun i => (b i).pull (V i)) := by
  apply clear_cut h
  rw [Fuse.cut_pull]
  exact (h.comm u.clear e).pull u.cut

theorem Mobile.edge {U V U' V'} (u : g.Mobile f U V) (v : g.Mobile k U' V')
    (e : ∀ᶠ i in g.U.f, a i ≫ₐ k i = f i ≫ₐ b i) :
    g.Blur (fun i => (a i).push (U i)) U' ↔ g.Blur (fun i => (b i).push (V i)) V' :=
  (u.push v.clear e).blur v

open Cube

theorem mobile_gap {n : ℕ} {A B : ∀ i, Vtx n → g.C i}
    {E : ∀ i s t, Edge s t → Mor (A i s) (A i t)}
    {D : ∀ i s t, Edge s t → Mor (B i s) (B i t)}
    {U L : ∀ i s, Sb (A i s)} {V R : ∀ i s, Sb (B i s)}
    (P : Vtx n → Prop) (f : ∀ s i, Mor (A i s) (B i s))
    (h : ∀ s, P s → g.Mobile (f s) (fun i => U i s) (fun i => V i s))
    (l : ∀ s, P s → g.Mobile (f s) (fun i => L i s) (fun i => R i s))
    (e : ∀ s t, P s → P t → ∀ j,
      ∀ᶠ i in g.U.f, E i s t j ≫ₐ f t i = f s i ≫ₐ D i s t j)
    (q : ℕ) (p : ∀ s, q ≤ level s + 1 → level s ≤ q+1 → P s) :
    g.Thin (fun i => gap (A i) (E i) (U i) (L i) q) ↔
      g.Thin (fun i => gap (B i) (D i) (V i) (R i) q) := by
  let x := (g.fuse.gap_iso B D V R q).some
  unfold Thin
  rw [← g.isZero_obj, ← g.isZero_obj, ← g.ν_eq_zero, ← g.ν_eq_zero, g.ν_iso x]
  apply iff_of_eq
  exact congrArg (· = 0) (g.ν_iso (Fuse.Seam.gap_iso_on P
    (fun s a => (h s a).clear.seam)
    (fun s t a b j => (h s a).clear.comm (h t b).clear (e s t a b j))
    (fun s a => (h s a).cut)
    (fun s a => (l s a).cut) q p).some)

end Fog

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
