/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.MaxRange
public import OAI.NumberTheory.RankCircuits.Flags.Hinge
public import OAI.NumberTheory.RankCircuits.Flags.Covered

namespace OAI.NumberTheory.RankCircuits
open NSA

public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace NSA.Scale
variable {g : Scale}

theorem covered_Icc {I : Obj} (a b : I → g.R) (la : Legal a) (lb : Legal b)
    (h : ∀ i, a i ≤ b i) :
    Covered (fun i => Set.Icc (a i) (b i)) := by
  refine Covered.of_token MeshIndex inferInstance (fun i j => ⟨_,probeMesh_bounds (h i) j⟩)
    (by legal) ?_
  rintro i ⟨x,l,u⟩
  obtain ⟨j,e⟩ := probeMesh_surject l u
  exact ⟨j,Subtype.ext e⟩

/-- Mean value principle via lower left slope. -/
theorem mean_value {a b : g.R} (hab : a ≤ b) (f : g.R → g.R) (hf : Legal f)
    (h : ∀ x, a < x → x ≤ b → ∀ δ, 0 < δ →
      ∃ y, a ≤ y ∧ y < x ∧ f x ≤ f y + δ*(x-y)) : f b ≤ f a := by
  rcases hab.eq_or_lt with e|e
  · rw [e]
  by_contra! g₁
  let δ := (f b - f a)/(b-a) / 4
  have pos : 0 < δ := by cash
  let v x := f x - 2*δ*x
  have vb : v a < v b := by cash
  obtain ⟨x,hx,kx,w⟩ := Legal.max_interval (f := v) (by unfold v; legal) hab
  have ux : v a < v x := vb.trans_le (w b hab le_rfl)
  have px := lt_of_le_of_ne hx (fun eq => ux.ne (congrArg v eq))
  obtain ⟨y,hy,p,q⟩ := h x px kx δ pos
  have : v y ≤ v x := w y hy (p.le.trans kx)
  unfold v at this
  cash -zeta only [p,q,pos,this]

/-- A convenient squared-increment variant. -/
theorem mean_value_sq {a b : g.R} (hab : a ≤ b) (f : g.R → g.R) (hf : Legal f)
    (c : g.R) (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → f y ≤ f x + c * (y-x)^2) :
    f b ≤ f a := by
  refine mean_value hab f hf ?_
  intro y e k δ d
  let x := max a (y-δ/(|c|+1))
  have u : a ≤ x := le_max_left ..
  have v : x < y := max_lt e (by cash)
  have z : y-x ≤ δ/(|c|+1) := by cash
  refine ⟨x,u,v,(h _ _ u v.le k).trans ?_⟩
  have r := (le_div_iff₀' (by cash)).mp z
  have s : c*(y-x) ≤ δ := by cash -zeta only [v,r,|c|-c]
  cash -zeta only [v,s]

end NSA.Scale

namespace Arena.Pt

variable {g : Scale} {A : Arena g} {V : A.Obj} (X Y : V.Pt)

theorem tail_sq_lower (a b : g.R) :
    X.tail Y a ^ 2 + 2 * (b-a) * X.owe Y a ≤ X.tail Y b ^ 2 := by
  flat X Y with x y
  let z := x-y+a
  let w := x-y+b
  change max z 0 ^ 2 + 2 * (b-a) * max z 0 ≤ max w 0 ^ 2
  have e : b-a = w-z := by cash
  rw [e]
  cash -zeta [max w 0 - max z 0]

theorem tail_sq_upper (a b : g.R) :
    X.tail Y b ^ 2 ≤ X.tail Y a ^ 2 + 2 * (b-a) * X.owe Y a + (b-a)^2 * V.mass := by
  flat X Y with x y
  let z := x-y+a
  let w := x-y+b
  change max w 0 ^ 2 ≤ max z 0 ^ 2 + 2 * (b-a) * max z 0 + (b-a)^2 * 1
  have e : b-a = w-z := by cash
  rw [e]
  cash -zeta [w-z+max z 0]

variable {B : Arena g} {U : B.Obj} (Z W : U.Pt)

/-- If the owe of one pair dominates on a window, so does the
change in squared tail across the window. -/
theorem tail_change_le {a b : g.R} (hab : a ≤ b)
    (h : ∀ t, a ≤ t → t ≤ b → X.owe Y t ≤ Z.owe W t) :
    X.tail Y b ^ 2 - X.tail Y a ^ 2 ≤ Z.tail W b ^ 2 - Z.tail W a ^ 2 := by
  have := Scale.mean_value_sq hab (fun t => X.tail Y t ^ 2 - Z.tail W t ^ 2)
    (by legal) V.mass (by
      intro x y p q r
      cash only [q,h x p (q.trans r), X.tail_sq_upper Y x y, Z.tail_sq_lower W x y])
  cash

theorem tail_le_of_owe_le (b : g.R) (h : ∀ t, t ≤ b → X.owe Y t ≤ Z.owe W t) :
    X.tail Y b ≤ Z.tail W b := by
  obtain ⟨r,_,hr⟩ := X.exists_box
  obtain ⟨s,_,hs⟩ := Y.exists_box
  let a := min b (-r-s)
  have u := tail_change_le X Y Z W (show a ≤ b from min_le_left ..)
    (fun _ _ e => h _ e)
  have e : X.tail Y a = 0 := hr.tail_zero hs (by cash)
  rw [e] at u
  cash -zeta

theorem d_le_of_owe_le
    (h : ∀ t, t ≤ 0 → X.owe Y t ≤ Z.owe W t)
    (k : ∀ t, t ≤ 0 → Y.owe X t ≤ W.owe Z t) :
    X.d Y ≤ Z.d W := by
  have u := X.tail_sum Y 0
  have v := Z.tail_sum W 0
  simp only [neg_zero,shift_zero] at u v
  cash [tail_le_of_owe_le X Y Z W 0 h,tail_le_of_owe_le Y X W Z 0 k]

end Arena.Pt
end
end
end OAI.NumberTheory.RankCircuits
