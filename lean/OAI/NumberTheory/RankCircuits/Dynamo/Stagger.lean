module
public import OAI.NumberTheory.RankCircuits.Dynamo.Twice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.RP
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

@[trop_unfold] abbrev long := rQ 220

variable {A : Arena topS} {V : A.Obj}

/-- Infinitesimal step toward Y. -/
def step (X Y : V.Pt) (a : 𝕜) := X.seg Y (a/long)

/-- Aligned triples of neighbors, center and other neighbor, each pair of
rails from an actual update. Second copy spaced length len. -/
structure Rail (F : Loss V) (a b : 𝕜) (l x r : Rod V) : Prop where
  sum : a + b = 1
  cut : Cut F a b l.1 x.1 r.1
  cut' : Cut F a b l.2 x.2 r.2
  left : Aligned x l
  right : Aligned x r

namespace Rail

variable {F : Loss V} {a b} {l x r : Rod V}
  (h : Rail F a b l x r)
include h

theorem coeff : 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 := by
  xtrop [h.sum,h.cut.nonnegA,h.cut.nonnegB]

/-- Mixed slice update: first neighbor on second copy;
second on first and shortened. -/
private theorem mix [A.BoxCompact] {Y}
    (k : Cut F a long l.2 Y (step x.1 r.1 b)) :
    Close fine (x.1.seg x.2 (a/(a+long))) Y := by
  have cf := h.coeff
  have p : 0 ≤ b/long := by xtrop
  have q : b/long ≤ 1 := by xtrop
  have z : 0 < long := by trop
  have e : long*(b/long) = b := by xtrop
  unfold step at k
  have v := (h.cut.shorten p q z e).d k
  have w := (h.cut'.shorten p q z e).d k
  rw [Pt.d_self,mul_zero,add_zero] at v
  rw [Pt.d_self,mul_zero,zero_add] at w
  have u := Pt.d_seg_diag x.2 r.2 x.1 r.1 p q
  rw [x.2.d_comm x.1,r.2.d_comm r.1] at u
  have d : 0 < a+long := by cash
  have l1 : x.1.d Y ≤ a/(a+long) * l.1.d l.2 := by
    rwa [div_mul_eq_mul_div,le_div_iff₀' d]
  have l2 : x.2.d Y ≤ (1-a/(a+long))*((1-b/long)*x.1.d x.2 + b/long*r.1.d r.2) := by
    rw [show 1-a/(a+long) = long/(a+long) by cash,
      div_mul_eq_mul_div,le_div_iff₀' d]
    exact w.trans (mul_le_mul_of_nonneg_left u z.le)
  refine Close.of_short (by cash) (by cash) (by trop [h.left.len_bound]) ?_ ?_
  · xtrop only [cf,l1,h.left.len]
  xtrop only [cf,l2,h.right.len,
    (1-a/(a+long))*(b/long*(r.1.d r.2 - x.1.d x.2))]

theorem mixed [A.BoxCompact] :
    ∃ Y, Cut F a long l.2 Y (step x.1 r.1 b) ∧
      Close report x.1 Y ∧
      long * (step x.1 x.2 a).d Y ≺ₐ[report] 1 := by
  have cf := h.coeff
  obtain ⟨Y,k⟩ := post F h.cut.nonnegA (show 0 ≤ long by trop)
    (by trop) l.2 (step x.1 r.1 b)
  have near := h.mix k
  have p : 0 ≤ a/(a+long) := by xtrop
  have q : a/(a+long) ≤ 1 := by xtrop
  have d := x.1.d_seg_start x.2 p q
  rw [Pt.d_comm] at d
  have m := h.left.len_bound
  refine ⟨Y,k,?_,?_⟩
  · exact Close.trans (by trop) (show Close report (x.1.seg x.2 (a/(a+long))) Y by trop)
  have eq : long * (a/long - a/(a+long)) = a*(a/(a+long)) := by xtrop
  have short : long * (a/long - a/(a+long)) ≺ₐ[report] 1 := by trop
  have tri := (step x.1 x.2 a).d_triangle (x.1.seg x.2 (a/(a+long))) Y
  unfold step at tri ⊢
  rw [x.1.d_seg_same x.2 (by xtrop) (by xtrop) p q] at tri
  trop

end Rail
end OAI.NumberTheory.RankCircuits.Dynamo.RP
