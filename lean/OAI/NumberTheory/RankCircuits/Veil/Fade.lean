module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Veil.Run
public import OAI.NumberTheory.RankCircuits.Veil.Cloak
public import OAI.NumberTheory.RankCircuits.Veil.Paid

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Igneous.Rack
variable {E : EC.Env} {r : Rack} {j : EC.Job E}

theorem veil_walk (c : ℕ) (ρ : r.Registry j) :
    ∃ f : ℕ → r.Registry j, f 0 = 0 ∧ f (Nat.card r.Axis) = ρ ∧
      ∀ i < Nat.card r.Axis, ∃ p : r.Axis,
        veil c (f (i+1)) = veil c (f i) * veil c (Pi.single p (ρ p)) := by
  let e : r.Axis ≃ Fin (Nat.card r.Axis) := Finite.equivFin _
  let f (i : ℕ) (k : r.Axis) := if (e k).val < i then ρ k else 0
  refine ⟨f, funext fun k => ite_eq_right (Nat.not_lt_zero _),
    funext fun k => ite_eq_left (e k).isLt, fun i hi => ?_⟩
  let p := e.symm ⟨i,hi⟩
  refine ⟨p, ?_⟩
  funext t
  rw [Pi.mul_apply,veil,veil,veil,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  by_cases h : k = p
  · subst k
    simp [f,p]
  · have n : (e k).val ≠ i :=
      fun t => h (e.injective ((Fin.ext t).trans (e.apply_symm_apply _).symm))
    rw [Pi.single_eq_of_ne h, EC.Job.veilGate_zero, mul_one]
    rw [show f (i+1) k = f i k by
      simp only [f, show (e k).val < i+1 ↔ (e k).val < i by omega]]

end Igneous.Rack

namespace Harp
open NSA Igneous Growth ScaleSeq Square

variable {E : EC.Env}

@[internal] def dropAt (i : Axis) (x : GridM E) : Registry E := ★(Pi.single i x)

theorem veil_walk (c : ℕˢ) (ρ : Registry E) :
    ∃ f : ℕˢ ⟶ᵢ Registry E, f 0 = 0 ∧ f (hcard Axis) = ρ ∧
      ∀ i < hcard Axis, ∃ p : Axis,
        veil c (f (i+1)) = veil c (f i) * veil c (dropAt p (ρ p)) := by
  standardize
  exact Rack.veil_walk c ρ

theorem veil_voucher {c} (d : c ∣ masterN E) (p : Axis) (x : GridM E) :
    Voucher (tileColor E) (peg E (ifst p) (isnd p)) 0 (1+c^2) 0 0 0
      (veil c (dropAt p x)) := by
  standardize with d
  convert EC.Job.draw_veilGate _ d x _ _ _ using 1
  funext t
  rw [Rack.veil, Finset.prod_eq_single p]
  · rw [Pi.single_eq_same]
    rfl
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi,EC.Job.veilGate_zero]
  · simp

end Harp

namespace Archive
open NSA Igneous Growth ScaleSeq Square
open Harp Arena Dynamo

variable {z : Archive} [z.Ukulele] [z.RichHarp]
variable {X : z.Z.Pt} {r : Row} {t : ℝˢ}

theorem near_veil {ρ : Registry z.E} {c} (d : c ∣ masterN z.E)
    (f : X.Fits gS) (gentle : z.Gentle X)
    (paid : ∀ p, ρ p ≠ 0 → ∃ t, |t| ≤ clockCap ∧
      gS.Mod (z.harp.dense (j z.E (ifst p) t) X).val ∧
      gS.Tiny ((c:ℝˢ)^2 * price z.E (ifst p) t (isnd p))) :
    X.Near gS (z.sound (veil c ρ) X) := by
  let g (σ) := z.sound (veil c σ)
  have u (p) : X.Near gS (g (dropAt p (ρ p)) X) := by
    unfold g
    by_cases h : ρ p = 0
    · rw [h,show dropAt p (0 : GridM z.E) = 0 by standardize; simp,
        veil_zero,sound_one]
      exact Pt.Near.refl _
    obtain ⟨t,clk,m,cheap⟩ := paid p h
    have v := vivid_veil c (dropAt p (ρ p))
    refine near_sound_of_tiny_noise v f
      (tiny_noise_of_voucher gentle f clk m ?_ (veil_voucher d p _) v)
    rw [show ((1+c^2:ℕˢ):ℝˢ) = 1+(c:ℝˢ)^2 by standardize; simp,add_mul,one_mul]
    have piece := Stencil.rate_bounds (Stencil.axis_sized (isnd p)) z.E (ifst p) clk
    rw [Stencil.axis_rate] at piece
    generalize price _ _ _ _ = δ at piece cheap ⊢
    trop only [cheap,piece]
  obtain ⟨q,b,e,w⟩ := veil_walk c ρ
  have r := run_down (g:=topS) (a:=gS.v) (by trop)
    (fun i => X.d (g (q i) X)) (n:=hcard Axis) (by trop only [veil_size])
    (by
      intro i hi
      obtain ⟨p,m⟩ := w i hi
      have h := X.d_triangle (g (q i) X) (g (q (i+1)) X)
      have k : (g (q i) X).d (g (q (i+1)) X) =
          X.d (g (dropAt p (ρ p)) X) := by
        unfold g
        rw [m,z.sound_mul (vivid_veil ..) (vivid_veil ..),
          Arena.Obj.Iso.mul_apply, Arena.Obj.Iso.d]
      rw [k] at h
      rtrop only [h,u p])
    (by unfold g; legal)
  rw [e,b] at r
  unfold g at r
  rw [veil_zero,sound_one,Arena.Obj.Iso.one_apply,Pt.d_self] at r
  rtrop only [r]

end Archive
end OAI.NumberTheory.RankCircuits
