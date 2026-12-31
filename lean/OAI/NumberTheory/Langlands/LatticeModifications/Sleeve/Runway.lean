module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Base
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Tar
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face
import Mathlib.Tactic.Linarith

/-!
# Paying a premium on both hubs
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open Supply

open Mandate
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y}

abbrev corner (P : Site l y) (a : Bool) : P.side a :=
  match a with
  | false => P.i
  | true => P.j

abbrev railWidth (P : Site l y) (a : Bool) (x : Col → ℚ) : Col → ℚ :=
  (P.side a).extend ((P.side a).pack x)

def net (P : Site l y) (a : Bool) (x : Col → ℚ) (g : ℚ) : Col → ℚ :=
  railWidth P a x - Pi.single (corner P a : Col) g

/-- Both hubs fund a premium `g`; active yaw `u` affordable up to the
aperture `A` even net of the premium. -/
structure Runway (P : Site l y) (g : ℚ) (a : Bool) (A : ℚ) (x : Col → ℚ) (u : ℚ) : Prop where
  white : P.F.White x
  hub (d) : g < x (corner P d)
  nonneg : 0 ≤ u
  bound : u ≤ XP.cap (P.side a) A x - A * g

variable {g A : ℚ} {a : Bool} {x : Col → ℚ} {u : ℚ}

lemma railWidth_eq {c} (h : c ∈ P.side a) : railWidth P a x c = x c := by
  rw [railWidth,Face.extend_apply,dite_eq_left h]
  rfl

lemma net_pos (large : g < x (corner P a)) :
    0 < net P a x g (corner P a) := by
  rw [net,Pi.sub_apply,railWidth_eq (corner P a).property,Pi.single_eq_same]
  exact sub_pos.mpr large

lemma net_white (p : P.Good) (large : g < x (corner P a)) (nonneg : 0 ≤ x) :
    (P.side a).White (net P a x g) where
  supports c hc := by
    rw [net,Pi.sub_apply,railWidth,Face.extend_apply,dite_eq_right hc]
    have n : c ≠ (corner P a : Col) := fun e => hc (e.symm ▸ (corner P a).property)
    rw [Pi.single_eq_of_ne n,sub_zero]
  nonneg c := by
    by_cases e : c = (corner P a : Col)
    · exact e.symm ▸ (net_pos large).le
    rw [net,Pi.sub_apply,Pi.single_eq_of_ne e,sub_zero]
    exact Face.extend_nonneg (F := P.side a) (fun d => nonneg d) c
  positive z hz := by
    have m : ∃ w, (P.side a).slots = {w} := by
      cases a
      · exact ⟨_,p.left⟩
      · exact ⟨_,p.right⟩
    obtain ⟨w,v⟩ := m
    have i : (corner P a : Col).1 ∈ (P.side a).slots :=
      Finset.mem_image_of_mem _ (corner P a).property
    rw [v,Finset.mem_singleton] at i hz
    rw [hz,← i]
    exact ⟨_,net_pos large⟩

lemma cap_rail :
    XP.cap (P.side a) A (railWidth P a x) = XP.cap (P.side a) A x :=
  congrArg (A * ·) (Finset.sum_congr rfl fun _ h => railWidth_eq h)

lemma cap_net :
    XP.cap (P.side a) A (net P a x g) = XP.cap (P.side a) A x - A*g := by
  rw [← cap_rail (x := x)]
  simp only [XP.cap,net,Pi.sub_apply,Finset.sum_sub_distrib,mul_sub]
  rw [Finset.sum_eq_single_of_mem (f := Pi.single (corner P a : Col) g) _ (corner P a).property
    (fun c _ n => Pi.single_eq_of_ne n _),Pi.single_eq_same]

namespace Runway

lemma mono {g'} (k : Runway P g a A x u) (n : 0 ≤ A) (lo : g' ≤ g) :
    Runway P g' a A x u :=
  ⟨k.white, fun d => lo.trans_lt (k.hub d), k.nonneg,
    k.bound.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left lo n) _)⟩

lemma white_net (k : Runway P g a A x u) (p : P.Good) (d) :
    (P.side d).White (net P d x g) := net_white p (k.hub d) k.white.nonneg

lemma live (k : Runway P g a A x u) (p : P.Good) :
    XP.Live (P.side a) A (net P a x g) u :=
  ⟨k.white_net p _,k.nonneg,by rw [cap_net]; exact k.bound⟩


lemma of_half (w : P.F.White x) (hg : 0 ≤ g) (large : ∀ d, 2*g < x (corner P d))
    (n : 0 ≤ A) (nn : 0 ≤ u) (h : u ≤ XP.cap (P.side a) (A/2) x) :
    Runway P g a A x u where
  white := w
  hub d := by linarith [large d]
  nonneg := nn
  bound := by
    have b : 2*g ≤ ∑ c ∈ P.side a, x c :=
      (large a).le.trans (Finset.single_le_sum (fun c _ => w.nonneg c) (corner P a).property)
    unfold XP.cap at h ⊢
    linarith [mul_le_mul_of_nonneg_left b n]
