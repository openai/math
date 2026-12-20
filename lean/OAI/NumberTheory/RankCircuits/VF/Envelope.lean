/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Tally.Val
public import OAI.NumberTheory.RankCircuits.VF.Pressure
public import OAI.NumberTheory.RankCircuits.HX.DimPi
public import OAI.NumberTheory.RankCircuits.Flags.Mesh

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square.Curve.Bundle

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

open scoped HX.Sizes

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
variable [C.Compact]
variable {X Y : C.Obj} {X' Y' : HPrime → H.Obj} (a : W.Bundle X X') (b : W.Bundle Y Y')

open Tally

variable [W.Graded]

omit [C.Compact] in
theorem nestify (s : Grain G) [g.Small s.cell] (U : s.cell → X.Sub)
    (l : Legal U)
    (h : ∀ i j, s.right i < s.right j → g.Tiny ((U j).leak (U i)).val) :
    ∃ D : X.Flag, D.On s ∧
      ∀ (i : s.cell) u, s.Has i u → g.Tiny ((D.cut u).delta (U i)).val := by
  let f (i j : s.cell) := if s.right i ≤ s.right j then U j else (⊥ : X.Sub)
  have lf : Legal f := by unfold f; legal
  let V (i) := Obj.Sub.join (f i)
  have v : Legal V := by unfold V; legal
  have n : Flag.Nested V := by
    intro i j lt
    refine Obj.Sub.join_mono (fun k => ?_)
    split
    · rename_i a; rw [ite_eq_left (lt.le.trans a)]
    · exact bot_le
  refine ⟨Flag.steps s V n,Flag.steps_on ..,fun i u q => ?_⟩
  rw [Flag.steps_cell _ _ q]
  unfold Obj.Sub.delta
  rw [Obj.Sub.leak_eq_zero.mpr (show U i ≤ V i from
    le_trans (by simp [f]) (Obj.Sub.le_join (f i) i)),add_zero]
  have : g.Tiny (Scale.sum (fun j => (f i j).leak (U i))).val := by
    have := g.small_mod s.cell
    vfocus_sum
    intro j
    unfold f; split
    · rename_i le
      rcases le.lt_or_eq with lt|eq
      · exact h i j lt
      rw [s.right_injective eq,Obj.Sub.leak_self]; rtrop
    · rw [Obj.Sub.leak_eq_zero.mpr bot_le]
      rtrop
  have q : (V i).leak (U i) ≤ Scale.sum (fun j => (f i j).leak (U i)) :=
    Obj.Sub.join_leak (f i) (U i)
  rtrop only [this,q,(V i).leak_nonneg (U i)]

omit [C.Compact] in
private theorem pressure_mesh (g : Scale) (gh : g < t.h)
    (c : G.R) (c0 : 0 ≤ c) (cm : g.Mod c.val)
    (b : ℝˢ) (b0 : 0 ≤ b) (bm : g.Mod b) :
    ∃ s : Grain G, t.h.Small s.cell ∧ s.lo = -b ∧ s.hi = b ∧
      ∃ w : s.cell → G.R, Legal w ∧
      (∀ i j, s.right i < s.right j →
        0 < w j - w i ∧ t.h.Mod ((w j-w i).val)⁻¹) ∧
      ∀ i u, s.Has i u → w i =ₐ[G.res g.v] 2*c*G.res u := by
  let e := t.h.v⁻¹
  have ep : 0 < e := by unfold e; trop
  have em : t.h.Mod e⁻¹ := by unfold e; trop
  have et : g.Tiny e := by unfold e; trop
  let s := Grain.mesh G (-b) b e (by trop) (by trop)
  have m : s.HasMesh (-b) b (min (b- -b) (e/2)) e := Grain.mesh_spec
  refine ⟨s,?_,m.lo,m.hi,fun i => (2*c+G.res e)*G.res' _ (s.right_mod i), by legal,?_,?_⟩
  · let : t.h.Small s.index := by
      have : (s.card : ℝˢ) ≤ (b- -b)/e + 2 := Grain.mesh_card
      refine ⟨?_, ?_⟩
      · exact (inferInstance : G.Small s.index).finite
      · change t.h.Mod (s.card : ℝˢ)
        trop
    unfold Grain.cell
    infer_instance
  · intro i j lt
    have lb := m.lower j
    have li := Grain.le_left (s.right_mem i) lt
    have dif : e/2 ≤ s.right j - s.right i := by trop [m.lo,m.hi]
    simp only [Scale.res']
    rw [← mul_sub]
    rtrop [t.gaps,m.lo,m.hi]
  · intro i u hu
    simp only [Scale.res']
    have di : G.res (s.right i) =ₐ[G.res g.v] G.res u := by rtrop [t.gaps,m.lo,m.hi,m.upper i]
    rw [add_mul]
    have eq : 2*c*G.res (s.right i) - 2*c*G.res u = 2*c*(G.res (s.right i)-G.res u) :=
      (mul_sub ..).symm
    rtrop [m.lo,m.hi]

/-- A flag maximizing pressure through g cutwise. -/
theorem pressure_flag (g : Scale) (gh : g < t.h)
    (c : G.R) (c0 : 0 ≤ c) (cm : g.Mod c.val)
    (b : ℝˢ) (b0 : 0 ≤ b) (bm : g.Mod b)
    (dm : g.Mod X.dim.val)
    (F : X.Flag) (fit : F.Fits t.h) :
    ∃ D : X.Flag, D.box b ∧ ∀ u, -b < u → u ≤ b →
      a.pressure F c (2*c*G.res u) (D.cut u) =ₐ[G.res g.v] a.peak F c (2*c*G.res u) := by
  have : Legal X' := a.legal_hot
  obtain ⟨s,_,lo,hi,w,wl,inc,p⟩ := pressure_mesh g gh c c0 cm b b0 bm
  obtain ⟨U,l,mx⟩ := (stocked_sub (fun _ : s.cell => X)).max
    (fun i => a.pressure F c (w i)) (by unfold pressure; rich)
  have order (i j) (h : s.right i < s.right j) : t.h.Tiny ((U j).leak (U i)).val := by
    have eq (i) : a.pressure F c (w i) (U i) = a.peak F c (w i) :=
      le_antisymm (a.pressure_le ..) (mx i _)
    rtrop only [inc i j h,a.pressure_order F c c0 (eq j) (eq i)]
  obtain ⟨D,ds,d⟩ := nestify s U l order
  refine ⟨D,?_,fun u ub bu => ?_⟩
  · have := ds.within
    rwa [lo,hi] at this
  obtain ⟨i,qi⟩ := (show s.Inside u by trop).exists_has
  have pi := p i u qi
  obtain ⟨V,v⟩ := a.peak_attain F c (2*c*G.res u)
  have r (Z) : a.pressure F c (w i) Z =ₐ[G.res g.v] a.pressure F c (2*c*G.res u) Z := by
    rtrop only [pi,dm,gh,a.pressure_shift F c (w i) (2*c*G.res u) Z]
  have j : a.pressure F c (w i) (D.cut u) =ₐ[G.res g.v] a.pressure F c (w i) (U i) := by
    obtain ⟨y,ym,yf⟩ := fit
    rtrop only [pi,gh,ub,bu,bm,cm,d i u qi,ym,
      a.pressure_slope F c (w i) c0 yf (by trop) (D.cut u) (U i),a.d_lip (D.cut u) (U i)]
  trop only [j,r (D.cut u),r V,mx i V,v,a.pressure_le F c (2*c*G.res u) (D.cut u)]

end OAI.NumberTheory.RankCircuits.Square.Curve.Bundle
