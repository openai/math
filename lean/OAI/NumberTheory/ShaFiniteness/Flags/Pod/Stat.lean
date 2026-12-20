module

import OAI.NumberTheory.EllipticRank.XTR.Metric
public import OAI.NumberTheory.ShaFiniteness.Flags.Pod.Quote

/-!
# A positive functional from the raw apartment

Unnormalized lane-wise moments, on pairs of scores. We use a relation instead
of defining an expectation on an explicit space of functions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Pod
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096


open Set

abbrev Test := ℝ × ℝ → ℝ
def rect (a b : ℝ) : Set (ℝ × ℝ) := Ici a ×ˢ Iio b
def callSq (z a : ℝ) : ℝ := max (z + a) 0 ^ 2

lemma callSq_nonneg (z a) : 0 ≤ callSq z a := sq_nonneg _

@[internal] def ex (f : Test) (x y : ℝˢ) : ℝˢ := ★(f (x,y))

open HX.Obj Tally

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
  {c : Book V}
variable {L : Type*} [RankLat L] {ρ : GateAction L} {S : CompleteSublattice L}
  (P : Panels c ρ S)

variable {X Y : V.Flag}

def Stat (X Y : V.Flag) (f : Test) (r : G.R) : Prop :=
  ∀ (F : V.Frame) (x : F.Code X) (y : F.Code Y),
    ∃ g : F.index → G.R,
      Legal g ∧ (∀ i, ex f (x.val i) (y.val i) =ₐ[G.v] (g i).val) ∧
      r = Scale.sum fun i => g i * F.mass i

namespace Stat

variable {f g : Test} {r s : G.R}

lemma mono (hf : Stat X Y f r) (hg : Stat X Y g s) (h : f ≤ g) : r ≤ s := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  obtain ⟨a,la,ea,rfl⟩ := hf F x y
  obtain ⟨b,lb,eb,rfl⟩ := hg F x y
  refine Scale.sum_mono (by legal) (by legal) fun i =>
    mul_le_mul_of_nonneg_right ?_ (F.mass_nonneg _)
  have : ex f (x.val i) (y.val i) ≤ ex g (x.val i) (y.val i) := by
    standardize; exact h _
  rtrop [ea i, eb i]

lemma add (hf : Stat X Y f r) (hg : Stat X Y g s) :
    Stat X Y (f+g) (r+s) := by
  intro F x y
  obtain ⟨a,la,ea,rfl⟩ := hf F x y
  obtain ⟨b,lb,eb,rfl⟩ := hg F x y
  refine ⟨fun i => a i + b i, by legal, fun i => ?_, ?_⟩
  · have e (u v) : ex (f+g) u v = ex f u v + ex g u v := by standardize; rfl
    rw [e]; rtrop [ea i, eb i]
  · simp_rw [add_mul]; rw [Scale.sum_add (by legal) (by legal)]

lemma smul (t : ℝ) (hf : Stat X Y f r) : Stat X Y (t • f) (G.ofReal t * r) := by
  intro F x y
  obtain ⟨a,la,ea,rfl⟩ := hf F x y
  refine ⟨fun i => G.ofReal t * a i, by legal, fun i => ?_, ?_⟩
  · have e (u v) : ex (t • f) u v = std t * ex f u v := by standardize; rfl
    rw [e]
    have e' : (G.ofReal t).val = std t := rfl
    rw [Scale.R.val_mul,e']; exact (ea i).mul_left (by trop)
  · simp_rw [mul_assoc]; rw [Scale.sum_mul _ (by legal)]

open Classical in
lemma gap (a b) : Stat X Y ((rect a b).indicator 1) (rawGap (X.cut (std a)) (Y.cut (std b))) := by
  intro F x y
  refine ⟨fun i => if std a ≤ x.val i ∧ y.val i < std b then 1 else 0,
    by legal, fun i => ?_, ?_⟩
  · have e (u v) : ex ((rect a b).indicator 1) u v =
        if std a ≤ u ∧ v < std b then 1 else 0 := by standardize; simp [rect,Set.indicator]
    rw [e]; dsimp only; split <;> rtrop
  · rw [rawGap, (x.marks _).dim, ((x.marks _).inf (y.marks _)).dim]
    focus_sum
    intro i
    by_cases h : std a ≤ x.val i <;> simp [h]
    rcases lt_or_ge (y.val i) (std b) with k|k <;> simp [k]

lemma dist : Stat X Y (fun z => (z.1-z.2)^2) (X.d Y ^ 2) := by
  intro F x y
  refine ⟨_,?_,?_,Frame.Code.d_sq x y⟩
  · legal
  intro i
  have e (u v) : ex (fun z => (z.1-z.2)^2) u v = (u-v)^2 := by standardize; rfl
  rw [e, Scale.R.val_pow]; unfold Frame.Code.res; apply AlmostEq.pow <;> rtrop

lemma tail (a) :
    Stat X Y (fun z => callSq (z.1-z.2) a) (X.tail Y (G.ofReal a) ^ 2) := by
  intro F x y
  rw [X.tail_eq_val]
  refine ⟨_,?_,?_,Frame.Code.d_sq ((x.shift _ _).sup y) y⟩
  · legal
  intro i
  have e (u v) : ex (fun z => callSq (z.1-z.2) a) u v =
      max (u-v+std a) 0 ^ 2 := by standardize; rfl
  rw [e, Frame.Code.res_sup, Frame.Code.res_shift, Scale.res_val, Scale.R.val_pow]
  have : (G.ofReal a).val = std a := rfl
  unfold Frame.Code.res
  apply AlmostEq.pow <;> rtrop

end Stat

namespace Panels

abbrev Dial := Gate × Vec

def raw (c : Book V) (p : Dial) (l : Path) : V.Flag :=
  c.flag (vector p.2) (relay (compress p.1) l)

/-- Positive-functional bridge. -/
def Moment (p q : Dial) (f : Test) (r : ℝ) : Prop :=
  ∃ a : Path → G.R, P.Quote a r ∧ ∀ l, Stat (raw c p l) (raw c q l) f (a l)

variable {P} {p q : Dial} {f g : Test} {r s : ℝ}

lemma Moment.add (hf : P.Moment p q f r) (hg : P.Moment p q g s) :
    P.Moment p q (f+g) (r+s) := by
  obtain ⟨a,x,h⟩ := hf; obtain ⟨b,y,k⟩ := hg
  exact ⟨_,x.add y, fun l => (h l).add (k l)⟩

lemma Moment.smul (t) (hf : P.Moment p q f r) :
    P.Moment p q (t • f) (t*r) := by
  obtain ⟨a,x,h⟩ := hf
  exact ⟨_,x.smul t, fun l => (h l).smul t⟩

lemma Moment.sub (hf : P.Moment p q f r) (hg : P.Moment p q g s) :
    P.Moment p q (f-g) (r-s) := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))

lemma Moment.mono (hf : P.Moment p q f r) (hg : P.Moment p q g s) (h : f ≤ g) :
    r ≤ s := by
  obtain ⟨a,x,u⟩ := hf; obtain ⟨b,y,v⟩ := hg
  exact x.le y (fun l => (u l).mono (v l) h)

variable (P)

lemma moment_rect (p q) (x y) :
    P.Moment p q ((rect x y).indicator 1)
      (gap (P.panel (p.1,p.2,x)) (P.panel (q.1,q.2,y))) :=
  ⟨_,P.cost _ _, fun _ => Stat.gap x y⟩

lemma moment_zero (p q) : P.Moment p q 0 0 := by
  simpa using (P.moment_rect p q 0 0).smul 0

end Panels
end OAI.NumberTheory.ShaFiniteness.Pod
