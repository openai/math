/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Delta.Energy
public import OAI.NumberTheory.RankCircuits.Lens.LowLens

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

namespace HX

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} [C.Rolls] {X Y Z : C.Obj} {B : G.R}

def Obj.Flag.Settled (B : G.R) (A : X.Flag) : Prop :=
  ∀ t, ∃ n, (A.cut t).Free B n

variable {A D : X.Flag}


theorem Obj.Flag.Settled.smul (a : A.Settled B) (f : X.Aut) :
    (f • A).Settled B := by
  intro t
  obtain ⟨n,h⟩ := a t
  exact ⟨n,(Sub.free_image_iff f.injective).mpr h⟩


namespace Hom

omit [C.Rolls] in
lemma energy_nonneg (f : X ⟶ₕ Y) (A D : X.Flag) : 0 ≤ f.energy A D :=
  Flag.chordSq_nonneg ..

variable {s t m : G.R}

theorem energy_roll (hx : X.Free B m) (s₀ : 0 ≤ s) (st : s ≤ t) (tb : t ≤ B)
    (a : A.Settled B) (d : D.Settled B) :
    t * (X.rollIm s).proj.energy A D ≤ s * (X.rollIm t).proj.energy A D := by
  unfold energy
  pond x y
  obtain ⟨n,u⟩ := a y
  obtain ⟨p,v⟩ := d y
  simp only [Flag.stain_id,leak_shadow]
  split
  · linarith only [
      Pas.Depth.bar_leak_ratio hx s₀ st tb
        (X.rollIm s).proj_ker (X.rollIm t).proj_ker (A.cut (y+x)) v,
      Pas.Depth.bar_leak_ratio hx s₀ st tb
        (X.rollIm s).proj_ker (X.rollIm t).proj_ker (D.cut (y+x)) u]
  · simp

theorem energy_bar {f : X ⟶ₕ Y} {g : X ⟶ₕ Z}
    (hx : X.Free B m) (s₀ : 0 ≤ s) (tb : t ≤ B)
    (a : A.Settled B) (d : D.Settled B)
    (hf : X.rollIm s ≤ f.ker) (hg : g.ker ≤ X.rollIm t) (mono : g.ker ≤ f.ker) :
    t * f.energy A D ≤ s * g.energy A D := by
  rcases le_total t s with h|h
  · exact mul_le_mul h (energy_le mono ..) (energy_nonneg ..) s₀
  calc
    _ ≤ t * (X.rollIm s).proj.energy A D := mul_le_mul_of_nonneg_left
      (energy_le (((X.rollIm s).proj_ker.le).trans hf) ..) (s₀.trans h)
    _ ≤ _ := (energy_roll hx s₀ h tb a d).trans
      (mul_le_mul_of_nonneg_left (energy_le (hg.trans (X.rollIm t).proj_ker.ge) ..) s₀)

end Hom
end HX

namespace Square.Params.Pairing

variable {z : Station} {s t t' : Slot} {p : HPrime} {k : ℕˢ}
variable (h : z.Pairing s t p k)
include h

lemma settled (A : (z.X s).Flag) :
    (z.dyHome s p .canon A).Settled z.B := by
  intro x; rw [z.cut_dyHome _ h.has]
  exact ⟨_,(z.barModel s h.has .canon).free _⟩


lemma energy_low (A D : (z.X s).Flag) :
    (z.lo s t p).energy (z.dyHome s p .canon A) (z.dyHome s p .canon D) ≤
      z.G.res (hitDepth s t p) * A.chordSq D := by
  unfold Hom.energy
  pond x y
  simp only [Flag.stain_id,Hom.leak_shadow,z.cut_dyHome _ h.has]
  split
  · have b := z.barModel s h.has .canon
    linarith only [h.lowProjection.lip b (A.cut (y+x)) (D.cut y),
      h.lowProjection.lip b (D.cut (y+x)) (A.cut y)]
  · simp


lemma energy_thick (h' : z.Pairing s t' p k) (le : t ≤ t')
    {A D : (z.Y s p .canon).Flag} (a : A.Settled z.B) (d : D.Settled z.B) :
    z.G.res (hitDepth' s t' p) * (z.lo s t p).energy A D ≤
      z.G.res (hitDepth s t p) * (z.lo s t' p).energy A D := by
  refine Hom.energy_bar (z.barModel s h.has .canon).ambient h.lowProjection.depth_nonneg
    (by rtrop only [h.has,h.low,h'.high])
    a d (z.le_lo_ker h) (z.lo_ker_le h') ?_
  have e := (z.focus_comm h' le_rfl le h).1
  rw [z.resY_self h.low h.has z.valid_canon,Hom.comp_id] at e
  intro i x hx
  rw [← e,Hom.mem_ker,Hom.comp_apply,Hom.mem_ker.mp hx,Hom.apply_zero]
