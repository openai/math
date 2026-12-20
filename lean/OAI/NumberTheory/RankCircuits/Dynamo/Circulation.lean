module
public import OAI.NumberTheory.RankCircuits.Dynamo.RodPath

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.RP
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} {V : A.Obj}

variable {x y k l : Rod V}

/-- Alignment across a set. -/
def Sheet (S : Set (Rod V)) := ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → Aligned x y

namespace Sheet

variable {S : Set (Rod V)} (h : Sheet S)
include h

private theorem flux_le
    (inPath : ∀ i, i ≤ mesh → path x y i ∈ S) (ik : k ∈ S) (il : l ∈ S) :
    flux k l x x ≤ₐ[sharp] flux k l y y := by
  have align i (a : i ≤ mesh) j (b : j ≤ mesh) :=
    h (inPath i a) (inPath j b)
  have first : 0+1 ≤ mesh := by xrtrop +cash
  have hx : 0 ≤ mesh := by xrtrop +cash
  have xy : Aligned x y := by simpa using align _ hx _ le_rfl
  have f0 := (flux_small (align _ hx _ first) (path_close x y xy first)
    (h (inPath _ hx) ik) (h (inPath _ hx) il)).1
  obtain ⟨n,e⟩ : ∃ n, n + 1 = mesh := ⟨mesh-1,by xrtrop +cash⟩
  have t : n ≤ mesh := by xrtrop +cash
  have f1 := (flux_small (align _ t _ e.le) (path_close x y xy e.le)
    (h (inPath _ t) ik) (h (inPath _ t) il)).2
  have asc := ascend_approx (s:=fine)
    (F:=fun i => flux k l (path x y i) (path x y (i+1)))
    (by legal) (n:=n) (by xrtrop +cash only [t])
    (by xrtrop +cash only [t] unfold [rQ]) (by
      intro i b
      have hi := inPath (i+1) (by xrtrop +cash only [e,b])
      exact (path_straight x y (by xrtrop +cash only [e,b]) align).bend
        (h hi ik) (h hi il))
  rw [path_left] at f0 asc
  rw [e,path_right] at f1 asc
  trop

/-- Along a segment in a sheet, the cross is the difference of potentials. -/
theorem circulation (joins : ∀ t, 0 ≤ t → t ≤ 1 → join x y (ρ t) ∈ S)
    (ik : k ∈ S) :
    cross x y =ₐ[sharp] cross x k - cross y k := by
  have ip i (b : i ≤ mesh) : path x y i ∈ S := by
    obtain ⟨_,p,q,e⟩ := path_on x y b
    exact e ▸ joins _ p q
  have iy : y ∈ S := by simpa using ip mesh le_rfl
  have a := h.flux_le ip iy ik
  have b := h.flux_le ip ik iy
  rw [flux_self,flux_self,cross_self] at a b
  trop

end Sheet
end OAI.NumberTheory.RankCircuits.Dynamo.RP
