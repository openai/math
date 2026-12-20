module

public import OAI.NumberTheory.RankCircuits.Sharp.Test.Station

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Spectrum DeskTheory
open scoped RealInnerProductSpace

namespace Stage

/-- Walls extend to ceilings on all slices at finite rate. -/
lemma wall_slice {K : Type} [Field K] {R : Stage K}
    (n : Normal R.S) (x : R.A)
    (h : ∀ U, IsCell U → HBd U →
      (∃ b > 0, ∀ q ∈ U, b ≤ ⟪n.v,q⟫) →
      R.p.e n.f U x = 0)
    {r : ℝ} {i : R.I} (hi : R.At i r) :
    Ceiling n R.p 0 (R.slice i x) := by
  let d := |r| + 1
  have d0 : d ≠ 0 := by unfold d; cash
  let V := half n.f.H d ∩ half (-n.f.H) d
  have plus := isCell_half n.f.H d0
  have minus := isCell_half (-n.f.H) d0
  have hv : IsCell V := plus.inter minus
  have vb : V ⊆ strip (-d) d := by
    rintro q ⟨h₁,h₂⟩
    rw [mem_half,Normal.inner_horiz] at h₁
    rw [mem_half,inner_neg_left,Normal.inner_horiz] at h₂
    exact ⟨by simpa using neg_lt_neg h₂,h₁⟩
  have keep : R.p.e n.f V (R.slice i x) = R.slice i x := by
    have dir : (hdir R.S).Same (.horiz n.f) := Normal.horiz_same ..
    have hi₁ := (hi.le x (show r < d by unfold d; cash) d0).cross dir.1
    have hi₂ := (hi.ge x (show -r < d by unfold d; cash) d0).cross dir.2

    rw [← R.p.inter n.f plus minus]
    exact (congrArg _ hi₂.eq).trans hi₁.eq
  intro b hb b0
  have hc := isCell_half (-n.v) (neg_ne_zero.mpr b0)
  have z : (-n).cut R.p (-b) (R.slice i x) = 0 := by
    rw [← keep]
    change R.p.e n.f (half (-n.v) (-b)) _ = 0
    rw [R.p.inter n.f hc hv, ← R.slice_comm i _ _ (hc.inter hv) x, h, map_zero]
    · exact hc.inter hv
    · exact ⟨-d,d,Set.inter_subset_right.trans vb⟩
    · exact ⟨b,hb,fun q hq => le_of_lt <| by simpa using hq.1⟩
  exact ⟨b0,by simpa only [z,add_zero] using n.split R.p b0 (R.slice i x)⟩

end Stage

open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    {S : Scene} {T : Tripods S} {P : Setup F S} {α β : Type}

variable (T) in
/-- Wall at a tilt line. -/
abbrev Barrier (x : Desk P α) (l : Line) (t : ℝ) (f : α → β) :=
  x.Wall (l.tilt T t).f (l.tilt T t).v f

namespace Barrier

variable [Finite β] {x : Desk P α} {v : FinPlace F}
         {l : Line} {t : ℝ} {f : α → β}

lemma mark (h : Barrier T x l t f) (s : Station K T x v) (g : β → K)
    {r : ℝ} {i} (hi : s.u.R.At i r) :
    s.u.R.Mark l (t*r) (s.u.R.slice i (s.u.tune (g ∘ f ∘ s.sym))) := by
  apply (hi _).untilt
  refine Stage.wall_slice (l.tilt T t) _ ?_ hi
  intro U c b e
  let cut := s.u.R.p.e (l.tilt T t).f U
  refine s.u.tune_rec (f ∘ s.sym) (fun z => cut z = 0) (map_zero cut) ?_ ?_ ?_ g
  · intro x y hx hy; rw [map_add,hx,hy,add_zero]
  · intro x hx k; rw [map_smul,hx,smul_zero]
  intro a _
  refine (s.u.ehear_zero ..).mpr (fun j => ?_)
  exact (s.carry.comp f).zero _ _ c b
    (fun y => Radio.coeff j (a y)) (h v U c b e _)

lemma slope (h : Barrier T x l t f) (s : Station K T x v) (g : β → K) :
    s.u.R.Slope l t (s.u.tune (g ∘ f ∘ s.sym)) :=
  fun p => h.mark s g p.loc

end Barrier

end OAI.NumberTheory.RankCircuits.Sharp
