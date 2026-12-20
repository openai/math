/- Changed for OAI.NumberTheory.EllipticRank. -/
module
public import OAI.NumberTheory.RankCircuits.Crystal.Exploit

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Harp
open NSA

open Growth ScaleSeq Igneous Arena Crystal.Port

variable {E : EC.Env} {A : Arena gS} {V : A.Obj}
variable {D : Instrument E V} {X : V.Pt} {q b : ℝˢ}

theorem cheap_chord {y : Rod E} (n : Neck E q) (sp : Sparse b) {T : gS.R}
    (step : ∀ i, octaveRate E q i ≤ 1 → ∀ sign,
     D.note (probeNote (octave E i • y) sign) X ≤ 2 * gS.res (octaveRate E q i) * T) :
    D.band sp.audible (chord y q n.cost) X ≤ T := by
  have qp : 0 ≤ q := by trop
  have m : Legal (fun i => gS.res (emittedRate E q b i)) :=
    gS.legal_res_of_mod (by legal) (fun i => by trop [emittedBound E qp b i])
  have tot :
      Scale.sum (fun i => D.band sp.audible (partChord y q i) X) ≤
        (4*T)*gS.res (octaveTotal E q b) := by
    rw [octaveTotal_res E qp (by trop)]
    generalize hf : (fun i => gS.res (emittedRate E q b i)) = f at m ⊢
    rw [← Scale.sum_mul _ m]
    apply Scale.sum_mono
    · legal
    · legal
    intro i
    subst f
    simp only [D.band_partChord, emittedRate]
    split
    · rename_i h
      rw [D.band_dual, Loss.add_apply]
      specialize step (hval i) (by
        rcases h with h|h
        · rw [h,octaveRate_zero]; trop
        · exact h.trans (min_le_right ..))
      cash [step (std false),step (std true)]
    · simp
  have lo := octaveTotal_ge E qp b
  have m : gS.Mod (octaveTotal E q b) := by trop [octaveTotal_upper E q b]
  have inv := volume_mod n.cost sp.audible
  have nn : 0 ≤ gS.res ((4 * octaveTotal E q b)⁻¹) := by rtrop
  rw [D.band_chord_apply]
  refine (mul_le_mul_of_nonneg_left tot nn).trans (le_of_eq ?_)
  rw [mul_right_comm 4 T _, ← mul_assoc, ← Scale.res_ofNat, ← Scale.res_mul (by trop) m,
    ← Scale.res_mul inv (by trop), inv_mul_cancel₀ (by trop),Scale.res_one,one_mul]

end OAI.NumberTheory.RankCircuits.Harp

namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive)

open Arena Tunnel
variable [PlaceAPI] [Rails] [z.Ukulele]
variable {s : Slot} {l : Low s}

open Harp Dynamo Crystal.Port
variable {X : z.Z.Pt} {C : NSA.Obj.{0}} {c : ToneSpace z.E ⟶ᵢ C} {m n : Rod z.E}

/-- Target sparse chord+tilt control at rate q. -/
def Riff (Y : (z.Pool s).Pt) (y : Rod z.E) (q P : ℝˢ) : Prop :=
  (∀ {b} (sp : Sparse b) h,
    ((z.poolHarp s).band sp.audible (chord y q h) Y).val ≤ₐ[gS.v] P) ∧
  (∀ i, (z.poolHarp s).note (tiltNote y i) Y = 0)

variable {z} {y : Rod z.E} {r t q : ℝˢ} {u : (z.Pool s).Aut}
variable (h : z.Exploit l X c m n y r t q u)
include h

lemma Exploit.riff [z.RichHarp] :
    z.Riff (u (z.onto l X)) y q (z.toot X m (q/r^2)) := by
  refine ⟨fun sp _ => ?_,h.tilt⟩
  have w := cheap_chord h.neck sp (fun _ => h.probe)
  rtrop [h.guard1.price]

omit h [z.Ukulele] [Rails] in
lemma Riff.raise {Y : (z.Pool s).Pt} {P P'} (r : z.Riff Y y q P) (h : P ≤ₐ[gS.v] P') :
    z.Riff Y y q P' :=
  ⟨fun sp hq => by trop [r.1 sp hq],r.2⟩

end OAI.NumberTheory.RankCircuits.Archive
