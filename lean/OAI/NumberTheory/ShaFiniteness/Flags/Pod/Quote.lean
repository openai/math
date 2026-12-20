module

public import OAI.NumberTheory.ShaFiniteness.Flags.Pod.Panels

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Pod
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096


variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
  {c : Book V}
variable {L : Type*} [RankLat L] {ρ : GateAction L} {S : CompleteSublattice L}
  (P : Panels c ρ S)

namespace Panels

def Quote (_ : Panels c ρ S) (f : Path → G.R) (r : ℝ) : Prop :=
  Legal f ∧ ∃ x, HasSt (ravg f / V.dim) x ∧ r = total L * x

variable {P} {f g : Path → G.R} {r s : ℝ}

lemma Quote.add (h : P.Quote f r) (k : P.Quote g s) :
    P.Quote (fun i => f i + g i) (r+s) := by
  obtain ⟨lf,x,h,rfl⟩ := h
  obtain ⟨lg,y,k,rfl⟩ := k
  refine ⟨by legal,x+y,?_,(mul_add ..).symm⟩
  rw [ravg_add lf lg,add_div]; exact h.add k

lemma Quote.sub (h : P.Quote f r) (k : P.Quote g s) :
    P.Quote (fun i => f i - g i) (r-s) := by
  obtain ⟨lf,x,h,rfl⟩ := h
  obtain ⟨lg,y,k,rfl⟩ := k
  refine ⟨by legal,x-y,?_,(mul_sub ..).symm⟩
  rw [ravg_sub lf lg,sub_div]; exact h.sub k

lemma Quote.smul (t : ℝ) (h : P.Quote f r) :
    P.Quote (fun i => G.ofReal t * f i) (t*r) := by
  obtain ⟨lf,x,h,rfl⟩ := h
  refine ⟨by legal,t*x,?_,mul_left_comm ..⟩
  rw [ravg_mul _ lf,mul_div_assoc]; exact (HasSt.ofReal _ _).mul h

lemma Quote.le (h : P.Quote f r) (k : P.Quote g s) (b : ∀ i, f i ≤ g i) :
    r ≤ s := by
  obtain ⟨lf,x,h,rfl⟩ := h
  obtain ⟨lg,y,k,rfl⟩ := k
  refine mul_le_mul_of_nonneg_left ((h.le k).mpr ?_) (total_nonneg _)
  have := div_le_div_of_nonneg_right (ravg_mono lf lg b) P.dim_pos.le
  trop only [this]

lemma Quote.eq (h : P.Quote f r) (k : P.Quote g s) (b : ∀ i, f i = g i) :
    r = s :=
  (h.le k fun i => (b i).le).antisymm (k.le h fun i => (b i).ge)

variable (P)

lemma zero : P.Quote (fun _ => 0) 0 :=
  ⟨by legal,0,by rw [ravg_const,zero_div]; exact .zero,by simp⟩

lemma mass : P.Quote (fun _ => V.dim) (total L) :=
  ⟨by legal,1,by rw [ravg_const,div_self P.dim_pos.ne']; exact .one,by simp⟩

lemma both (p q) :
    P.Quote (fun l => (rectangle c p l ⊓ rectangle c q l).dim)
      (len (P.panel p ⊓ P.panel q)) := by
  refine ⟨by legal,_,?_,P.value _ _⟩
  rw [ravg_div _ (by legal)]
  have h := ravg_unit (by legal) (intersection_unit c P.dim_pos p q)
  exact has_sts (show ravg (intersection c p q) ≼ 1 from by trop)

lemma one (p) : P.Quote (fun l => (rectangle c p l).dim) (len (P.panel p)) := by
  simpa using P.both p p

end Panels

def rawGap (A B : V.Sub) : G.R := A.dim - (A ⊓ B).dim

namespace Panels

lemma cost (p q) :
    P.Quote (fun l => rawGap (rectangle c p l) (rectangle c q l))
      (gap (P.panel p) (P.panel q)) := by
  rw [gap_eq]; exact (P.one p).sub (P.both p q)

lemma mono {p q} (h : ∀ l, rectangle c p l ≤ rectangle c q l) :
    P.panel p ≤ P.panel q :=
  gap_eq_zero.mp ((P.cost p q).eq P.zero fun l => by simp [rawGap,inf_eq_left.mpr (h _)])

lemma antitone (g : Gate) (a : Vec) : Antitone (fun x => P.panel (g,a,x)) :=
  fun _ _ h => P.mono fun _ => HX.Obj.Flag.antitone _ (std_strictMono.monotone h)

lemma panel_zero (g) (x : ℝ) : P.panel (g,0,x) = if x ≤ 0 then ⊤ else ⊥ := by
  have e : std x ≤ 0 ↔ x ≤ 0 := std_strictMono.le_iff_le
  split
  · next h => exact len_eq_total.mp ((P.one _).eq P.mass fun l => by
      simp [rectangle,vector_zero,c.zero,HX.Obj.Flag.cut_zero,e,h])
  · next h => exact len_eq_zero.mp ((P.one _).eq P.zero fun l => by
      simp [rectangle,vector_zero,c.zero,HX.Obj.Flag.cut_zero,e,h])

end Panels
end OAI.NumberTheory.ShaFiniteness.Pod
