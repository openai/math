/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Bid
public import OAI.NumberTheory.RankCircuits.Harp.Spark

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Tally Arena Dynamo Harp Harp.Pool Harp.Arc ScaleSeq
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]
variable {I A B : NSA.Obj.{0}} {g : Scale}
  {P : Pool z.E I} {X : z.Z.Pt}
  {a : QPack z.E I A}
  {d : QPack z.E I B}
variable {w : ℝˢ} {D : topS.R} {k : Counts B}

lemma clear_windfall [topS.Small A] [Nonempty A] (X)
    {a b : Book z.E A} (va : ∀ i, Vivid (a i)) (base : ∃ i, a i = 1)
    {v} (hv : Vivid v) (e : ∀ i, b i = v * a i) :
    z.windfall X a ≤ z.windfall X b := by
  have h (i) : z.sound (a i) X ≤ (z.sound v).symm (z.burst X b) := by
    rw [← (z.sound v).le_iff, Obj.Iso.apply_symm, ← Obj.Iso.mul_apply, ← z.sound_mul hv (va i)]
    have r := z.spit_le_burst (a:=b) (X:=X) i
    rw [e,z.spit_vivid (hv.mul (va i))] at r
    exact le_sup_left.trans r
  have l : z.burst X a ≤ (z.sound v).symm (z.burst X b) := by
    refine (z.burst_vivid va).mpr ⟨h,?_⟩
    obtain ⟨i,hi⟩ := base
    simpa [hi] using h i
  exact sub_le_sub (by simpa using Pt.tr_mono l) le_rfl

omit [z.Ukulele] in
lemma lines_reps (P : Pool z.E I) (k : Counts B) (d : QPack z.E I B) :
    P.lines (repeatBy k d) = repeatBy k (P.lines d) := by
  standardize; rfl

variable {z}

theorem Credit.bid (c : z.Credit g P X w d k D)
    (debit : z.Debit g P w a) (p : BeatPrice g w) (s : z.Stage g X)
    (pay : Pays (P.lines a) (P.lines (repeatBy k d))) :
    z.Bid g P X w a D where
  toDebit := debit
  price := p
  stage := s
  mod := c.mod p
  bound := by
    intro _ t safe
    have pa : Portable (P.lines a) :=
      ⟨debit.small.mono (by trop),fun i => by rw [lines_apply]; exact (debit.clear i).soft⟩
    obtain ⟨n,mn,lt⟩ := c.exponent p
    rw [lines_reps] at pay
    obtain ⟨v,vr,vs,e,se,h⟩ := sale pay pa c.cheap
      (c.small.mono (by trop)) (c.count p)
      (fun i => by rw [lines_apply]; exact (safe i).ring)
      (fun i => (safe i).size) lt (by trop)
    have := c.small
    have : topS.Small B := c.small.mono (by trop)
    have := Scale.small_hFin mn
    have : topS.Small (HFin n) := this.mono (by trop)
    have t1 := (c.heat p s n).cool se (by rw [c.sparkFee_total p lt]; exact c.mod_yield)
    rw [c.sparkFee_total p lt] at t1
    have t2 := div_le_div_of_nonneg_right (z.clear_windfall X (debit.vivid safe)
      ⟨_,Arc.first _ _ (std ())⟩ ⟨vs,vr⟩
      (fun i => (verses_apply _ _ _).trans (h i))) (show 0 ≤ topS.res w by rtrop)
    unfold scoreRoll; rtrop only [t1,t2,c.quote]

end OAI.NumberTheory.RankCircuits.Archive
