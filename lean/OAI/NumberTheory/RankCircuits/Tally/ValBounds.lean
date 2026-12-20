/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.Tally.NSA

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Tally.Val

open Growth NSA
open Summator (Valid mass)

variable {G : Scale} {ι : Sort*}

@[trop_unfold] def vale (s : ℝˢ) (x y : G.R) : Prop := x.val ≤ₐ[s] y.val
@[trop_unfold] def vaeq (s : ℝˢ) (x y : G.R) : Prop := x.val =ₐ[s] y.val
@[trop_unfold] def vgrow (s k : ℝˢ) (x _ : G.R) : Prop := x.val ≼ₐ[s] k
@[trop_unfold] def vtiny (s : ℝˢ) (x _ : G.R) : Prop := x.val ≺ₐ[s] 1

variable (S : (ι → G.R) → G.R) [Summator S]

/-- Infer a sufficient hypothesis for moderate mass. -/
class SmallMass (S : (ι → G.R) → G.R) [Summator S]
    (s : ℝˢ) (m : G.R) (side : outParam Prop) : Prop where
  elim : side → m = mass S → (mass S).val ≼ₐ[s] 1

instance (priority := low) (s : ℝˢ) (m : G.R) :
    SmallMass S s m (m.val ≼ₐ[s] 1) :=
  ⟨fun h e => e ▸ h⟩

instance (s : ℝˢ) : SmallMass S s 1 True where
  elim _ h := by rw [← h]; rtrop

instance (m : G.R) : SmallMass S G.v m True where
  elim _ _ := by rtrop

instance (s : Scale) (m : G.R) {I : Obj} (μ : HMeasure I) [HMeasure.SlimSupport μ]
    [G.ModMass μ] [s.ModMass μ] :
    SmallMass (reval μ) s.v m True where
  elim _ _ := by
    change (G.res (HMeasure.mass μ)).val ≼ₐ[s.v] 1
    rtrop [G.mod_mass μ,s.mod_mass μ]

variable (s : ℝˢ) (full : Bool)
variable {Q : (ι → Prop) → Prop} [t : Attains S full Q]
variable {m} [d : Display S m] {side} [h : SmallMass S s m side]

include t d h

theorem vale_of {f g} (hf : Valid S f) (hg : Valid S g) (b : side)
    {p} (hp : Q p) (pt : ∀ i, p i → vale s (f i) (g i)) :
    vale s (S f) (S g) := by
  rcases Attains.diff S full hp hf hg with e | ⟨pos,i,hi,e⟩
  · rtrop only [e]
  · rtrop only [e,pos,h.elim b d.eq_mass, pt i hi]

instance : Ascend S (vale s) full where
  Side := side
  Along := Q
  surely := t.sure
  lift b {_ _} hf hg hp := vale_of S s full hf hg b hp fun _ hi => hi

instance : Ascend S (vaeq s) full where
  Side := side
  Along := Q
  surely := t.sure
  lift b {_ _} hf hg hp :=
    AlmostLE.antisymm
      (vale_of S s full hf hg b hp fun _ hi => AlmostEq.le hi)
      (vale_of S s full hg hf b hp fun _ hi => (AlmostEq.symm hi).le)

instance : Ascend S (vtiny s) full where
  Side := side
  Along := Q
  surely := t.sure
  lift b {f _} hf _ hp := by
    have cert := Sums.zero S
    have a := vale_of S s full hf cert.valid b hp (fun _ hi => by rtrop only [hi])
    have c := vale_of S s full cert.valid hf b hp (fun _ hi => by rtrop only [hi])
    rw [cert.eq] at a c
    rtrop only [a,c]

instance (k : ℝˢ) : Ascend S (vgrow s k) full where
  Side := side
  Along := Q
  surely := t.sure
  lift b {f _} hf _ hp := by
    rcases t.bound hp hf with e | ⟨pos,i,hi,ub⟩
    · rtrop only [e]
    have neg := Sums.neg S (Sums.self S f hf)
    rcases t.bound hp neg.valid with e | ⟨_,j,hj,lb⟩
    · exact (pos.ne' e.1).elim
    rw [neg.eq] at lb
    rtrop only [pos,hi,ub,hj,lb,h.elim b d.eq_mass]

end OAI.NumberTheory.RankCircuits.Tally.Val
