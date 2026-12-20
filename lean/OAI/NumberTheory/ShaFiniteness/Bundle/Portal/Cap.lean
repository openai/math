module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Portal.Scores
import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Basic
import OAI.NumberTheory.ShaFiniteness.Bundle.ScoreDiagonal

/-!
# Closedness for degree relaxation
-/

@[expose] public section

noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage WC

variable {V I : Type} {wt : V → ℝ} {s : ScoreScale I} {W : I → WC wt}

namespace BundleFam

variable {C : Stage} {P : StagePortal s (fun i => (W i).C) C}
variable {A : BundleFam W} {x : C.Obj}
variable (c : P.Link A.obj x)

theorem closed_cap [C.Full] (hs : s.Free) : IsClosed {p : x.Cut × ℝ | A.Cap c p.1 p.2} := by
  rw [← closure_subset_iff_isClosed]
  rintro ⟨u,r⟩ h
  obtain ⟨U,rfl⟩ := c.cut_surj u
  let f : Bool → ∀ i, (A i).obj.Cut → ℝ
    | false => fun i X => d1 (U i) X
    | true => fun i X => (A i).price X
  let t := fun b : Bool => if b then r else 0
  have hd (X : A.obj.Cuts) :
      s.Reads (fun i => f false i (X i)) (dist (c.cut U) (c.cut X)) := by
    simp only [f, dist_eq_d1, d1_eq]
    exact (c.reads_gap U X).add (c.reads_gap X U)
  obtain ⟨X,hx,hX⟩ := s.diagonal hs f t (fun i => (A i).Good) (by
    intro _ ε hε
    obtain ⟨⟨v,q⟩, hq, hd'⟩ := Metric.mem_closure_iff.mp h ε hε
    change A.Cap c v q at hq
    obtain ⟨Y,rfl,hy⟩ := hq
    rw [Prod.dist_eq,max_lt_iff] at hd'
    refine ⟨Y,hy.1,?_⟩
    rintro (_|_) -
    · exact ((hd Y).tendsto.dist tendsto_const_nhds).eventually_lt_const
        (by simpa [t, Real.dist_eq] using hd'.1)
    · exact (hy.2.tendsto.dist tendsto_const_nhds).eventually_lt_const
        (by rw [dist_comm]; exact hd'.2))
  exact ⟨X,(dist_eq_zero.mp ((hd X).unique (hX false))).symm,hx,hX true⟩

theorem cap_bdd (ha : s.FitsBundle A) : ∃ t, ∀ u r, A.Cap c u r → r ≤ t := by
  obtain ⟨g,hg,h⟩ := ha.upper
  refine ⟨s.score g,?_⟩
  rintro _ _ ⟨X,rfl,hx⟩
  exact hx.le hg.reads (h.mono fun _ hi => hi _)

variable [∀ i, (W i).Sound]

theorem cap_bot : A.Cap c ⊥ 0 :=
  ⟨_,c.cut_bot,scores_of_deg s.reads_zero (.of_forall fun i => by simp)⟩

theorem cap_top (ha : s.FitsBundle A) : ∃ t, A.Cap c ⊤ t :=
  ⟨_,_,c.cut_top,scores_of_deg ha.mass.reads (.of_forall fun i => (A i).deg_top)⟩

end BundleFam

end OAI.NumberTheory.ShaFiniteness
