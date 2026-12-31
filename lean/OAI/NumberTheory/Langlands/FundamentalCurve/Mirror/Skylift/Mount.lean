module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Skylift.Display
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Skylift.See
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Rollback

/-! Marker optics after grading. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Spindle Filter Topology
open scoped Ac

set_option autoImplicit false

variable {I : Type} {U : UFrame I}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable {D : Ac.{0}} [Abel D] [Tensor D] [Measured D]
variable {h : Hub U C D}
variable {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]

open ED Code Torsion Marker Matrix
open scoped Space

namespace Skylift

variable {X : I → C} {A : D} (s : Skylift h κ X A)
variable {n Λ : Type} (r : ∀ i, κ i → Λ) (T : Shifts Λ n)
variable (c : ∀ i, Glass n Λ (X i))

variable [Space C] [LengthComplete C] [Space D]
variable [Phases] [Division] [TorsionData]
variable [Fintype n] [DecidableEq n]
variable {r T c}


variable (hl : h.Linear)

include hl

lemma glide (f : Focus U T s.gr r c) (l : Λ) :
    ∃ v : Slider n A,
      (∀ a b, s.Goes s (fun i => (c i).slide l a b) (v a b)) ∧ v.Fits (T l) := by
  have ex a b : ∃ w, s.Goes s (fun i => (c i).slide l a b) w :=
    ⟨_,_,fun i => (f.slide i l a b).maps,rfl⟩
  choose v gv using ex
  refine ⟨v,gv,?_⟩
  have g i := (f.valid i).slide l
  constructor
  · intro a
    exact (gv a a).unique (by simp only [fun i => (g i).same]; exact s.goes_aid)
  · intro a b c
    exact ((gv a b).seq (gv b c)).unique (by simp only [fun i => (g i).seq]; exact gv a c)
  · intro a p b t k hk
    apply (gv ..).unique
    simp_rw [fun i => (g i).line a p b t hk]
    exact (gv _ _).seq (s.goes_scalar hl _)


variable [UnaryLaws]

lemma optics (f : Focus U T s.gr r c) (l : Λ) :
    ∃ w, Survey.Optic T l (s.reels r c l) w ∧
      ∀ a, s.mounts r c l a (w 0 a) := by
  obtain ⟨v,gv,hv⟩ := s.glide hl f l
  have ex a b : ∃ x, (s.cell r l).incl ≫ₐ v a b = x ≫ₐ (s.cell r l).incl := by
    have h := ((gv a b).blockwise r).block l
    obtain ⟨x,hx⟩ := (s.cell r l).incl_monic.exists_lift ((s.cell r l).incl ≫ₐ v a b)
      (by rw [Mor.range_seq,Sb.range_incl]; rintro _ ⟨y,hy,rfl⟩; exact h hy)
    exact ⟨x,hx.symm⟩
  choose w ew using ex
  have can := (s.cell r l).incl_monic
  have fw : Slider.Fits w (T l) := by
    constructor
    · intro a
      apply can.cancel.mp
      rw [←ew,hv.same,Mor.aid_seq,Mor.seq_aid]
    · intro a b c
      apply can.cancel.mp
      rw [Mor.seq_assoc,←ew,←Mor.seq_assoc,←ew,Mor.seq_assoc,hv.seq,ew]
    · intro a p b t k hk
      apply can.cancel.mp
      rw [Space.smul_seq,←ew,←ew,hv.line _ _ _ _ hk,Space.seq_smul]
  have A i := (f.valid i).aerial
  refine ⟨w,⟨fun _ _ _ => s.piece_valid r _ l,fw, ?_,?_,?_,?_,?_,?_,?_⟩,
    fun a => ⟨_, gv 0 a, ew 0 a⟩⟩

  · intro p d u x hx t k hk
    exact s.tie r hl l (fun i _ h => ((A i).air p).deck h t hk) hx
  · intro p d u x hx a J _ e
    exact s.reframe r l (m:=fun t => t+a) (fun i _ h => ((A i).air p).shift h a) (hx _)
  · intro p d u x hx k hk
    exact s.rescale r hl l id (phase k) (fun i _ h => ((A i).air p).toLaw.with_phase h hk) hx
  · intro p d u x hx J _ e
    exact s.reframe r l (m:=fun t => -t) (fun i _ h => (A i).neg h) (hx _)
  · intro p d u x hx a
    exact s.rescale r hl l id _ (fun i _ h => ((A i).air p).mul h (theta_shift a)) hx
  · intro p d u x hx a b
    rw [reels,good] at hx ⊢
    simp only [Slider.path, ←Mor.seq_apply,←ew]
    simp only [Mor.seq_apply]
    exact s.adapt (m:=id) (fun t => gv (along p a t) (along p b t))
      (fun i => ((f.valid i).slide l).routes p a b d u) hx
  · intro d u g hg x
    exact s.flat r hl l (fun i => (A i).scalar hg) x

end Skylift

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
