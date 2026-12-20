module
public import OAI.NumberTheory.RankCircuits.Dynamo.Half

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.RP
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} {V : A.Obj}

/-- Staple the two edge contributions. -/
def Staple (F G : Loss V) (a b : 𝕜) (X L R : V.Pt) :=
  ∃ U W, Half F a b X L U W ∧ Half G b a X R W U

namespace Staple
variable {F G : Loss V} {a b} {X L R Y P Q : V.Pt}
  (h : Staple F G a b X L R)
include h

theorem sum : a+b = 1 :=
  let ⟨_,_,⟨_,_,_,g,_⟩,_⟩ := h; g.sum

theorem rev : Staple G F b a X R L :=
  let ⟨_,_,u,v⟩ := h; ⟨_,_,v,u⟩

theorem left : X.d L ≼ₐ[report] 1 := by
  obtain ⟨_,_,⟨l,x,r,g,c,d,_⟩,_⟩ := h
  trop [c.d d,g.left.symm.bound,l.2.d_comm x.1]

theorem joint [A.BoxCompact] (m : Y.d X ≼ₐ[report] 1) :
    (F+G) X ≤ₐ[report] (F+G) Y + a*work X Y L + b*work X Y R := by
  obtain ⟨_,_,u,v⟩ := h
  simp only [Loss.add_apply]
  trop [u.bill m,v.bill m]

theorem drift [A.BoxCompact] (m : Y.d X ≼ₐ[report] 1)
    (k : Cut (F+G) a b P Y Q) :
    Y.d X ^ 2 ≤ₐ[report] a * P.d L ^ 2 + b * Q.d R ^ 2 := by
  have g S T : 2*(work Y X S + work X Y T) + Y.d X ^ 2 ≤ S.d T ^ 2 := by
    cash [work_cs Y X S T,sq_nonneg (Y.d X - S.d T)]
  have p := mul_le_mul_of_nonneg_left (g P L) k.nonnegA
  have q := mul_le_mul_of_nonneg_left (g Q R) k.nonnegB
  have z := h.joint m
  have w := k.test X
  have : a*(Y.d X ^ 2) + b*(Y.d X ^ 2) = Y.d X ^ 2 := by rw [← add_mul,h.sum,one_mul]
  xtrop

theorem prices
    (k : Cut (F+G) a b P Y Q)
    (d : Close report X Y)
    (p : Y.d P ≼ₐ[report] 1) (q : Y.d Q ≼ₐ[report] 1) :
    F X =ₐ[report] F Y ∧ G X =ₐ[report] G Y := by
  have e := h.sum
  obtain ⟨_,_,u,v⟩ := h
  have a1 := mul_le_mul_of_nonneg_left (work_le Y X P) k.nonnegA
  have b1 := mul_le_mul_of_nonneg_left (work_le Y X Q) k.nonnegB
  have c := k.test X
  simp only [Loss.add_apply] at c
  trop [k.nonnegA,k.nonnegB,u.lower d,v.lower d]

end Staple
end OAI.NumberTheory.RankCircuits.Dynamo.RP
