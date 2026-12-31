module

public import OAI.NumberTheory.Langlands.LatticeModifications.Algebra
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tithe
public import OAI.NumberTheory.Langlands.AG.Cup.Atom
public import OAI.NumberTheory.Langlands.LatticeModifications.Costs.RowCosts

/-!
# Desk support certificates and intersections

Counter.waxy proves vanishing under Minted.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory AG Space Cup

namespace Wall.Counter

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
  (Q : Counter S σ)
  {X : Space R.k} {G : GD X} {f : X ⟶ Q.M.special.space}

def CoversAt (f : X ⟶ Q.M.special.space) (d : Q.E) : Prop :=
  ∀ x, ptMap (f ≫ Q.M.spIncl) x ∈ Q.costs.supp d

def Covers (f : X ⟶ Q.M.special.space) (r : List Q.E) : Prop :=
  ∀ d ∈ r, Q.CoversAt f d

abbrev lineAt (F : GD.Map G Q.M.special.gd f) :=
  (GD.linePull F).comp Q.H

variable {n : ℤ} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]

def sniff (μ : Q.O.Tax) (F : GD.Map G Q.M.special.gd f) (z : ECy X n)
    (xs : List (Q.ι → ℝ)) : ℝ :=
  if n = Q.O.fdim xs.length then
    μ.cup.app G (f ≫ Q.M.special.map) (xs.map (Q.lineAt F)) z else 0

def burn (μ : Q.O.Tax) (F : GD.Map G Q.M.special.gd f) (z : ECy X n) :
    Q.desk.Poly →ₗ[ℂ] ℂ :=
  Q.desk.gloss (Q.sniff μ F z)

/-- Auxiliary vanishing for any cup test on the support, after multiplying by arbitrary
additional symbols. -/
def Damp (μ : Q.O.Tax) (r : List Q.E) (p : Q.desk.Poly) : Prop :=
  ∀ {X : Space R.k} {n : ℤ} {G : GD X} {f : X ⟶ Q.M.special.space},
    Cup.Stage Q.M.special.gd G f → DimLE X n → Q.Covers f r →
    ∀ F z b, Q.burn μ (n := n) (f := f) (G := G) F z (p * b) = 0

variable {Q} {μ : Q.O.Tax} (F : GD.Map G Q.M.special.gd f)


lemma burn_derivs (z : ECy X n) (xs : List _) :
    Q.burn μ F z (xs.map Q.desk.deriv).prod = Q.sniff μ F z xs := by
  unfold burn
  apply Desk.Air.gloss_derivs
  exact {
    perm he := by
      unfold sniff; rw [he.length_eq, μ.cup.perm _ (he.map _)]
    add x y xs := by
      simp only [sniff,List.length_cons,List.map_cons,map_add]
      split
      · exact μ.cup.add ..
      · simp
    smul r x xs := by
      simp only [sniff,List.length_cons,List.map_cons,map_smul]
      split
      · exact μ.cup.smul ..
      · simp
  }


lemma burn_zero (p : Q.desk.Poly) :
    Q.burn μ F (0 : ECy X n) p = 0 := by
  induction p using Q.desk.derivs_induction with
  | derivs xs => rw [burn_derivs,sniff]; split <;> simp
  | add _ _ i j => rw [map_add,i,j,add_zero]
  | smul _ _ i => rw [map_smul,i,smul_zero]

lemma burn_add (z z' : ECy X n) (p : Q.desk.Poly) :
    Q.burn μ F (z + z') p = Q.burn μ F z p + Q.burn μ F z' p := by
  induction p using Q.desk.derivs_induction with
  | derivs xs =>
    simp only [burn_derivs,sniff]
    split <;> simp
  | add _ _ i j => rw [map_add,i,j,map_add,map_add,add_add_add_comm]
  | smul _ _ i => rw [map_smul,i,smul_add, map_smul, map_smul]

lemma burn_deriv_zero (z : ECy X n) (x) (hx : Q.lineAt F x = 0) (p : Q.desk.Poly) :
    Q.burn μ F z (Q.desk.deriv x * p) = 0 := by
  induction p using Q.desk.derivs_induction with
  | derivs xs =>
    rw [show Q.desk.deriv x * (xs.map Q.desk.deriv).prod = ((x :: xs).map Q.desk.deriv).prod from rfl,burn_derivs,sniff]
    split <;> simp only [List.map_cons,hx,μ.cup.zero,Complex.ofReal_zero]
  | add _ _ i j => rw [mul_add,map_add,i,j,add_zero]
  | smul _ _ i => rw [mul_smul_comm,map_smul,i,smul_zero]

variable {d₀ : ℕ} (fert : Q.M.Fertile d₀)
include fert

omit [Finite σ] [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] in
lemma portAt (xs : List _) : ∀ y ∈ xs.map (Q.lineAt F), y ∈ port G := by
  intro _ hy
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
  exact port_pull (by rw [fert.port]; exact trivial) F


omit [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] in
/-- A vertical symbol is represented by a stroke cutting exactly the assigned support. -/
lemma wickStroke (d : Q.E) : ∃ D : Stroke G,
    D.zeros = ptMap (f ≫ Q.M.spIncl) ⁻¹' Q.costs.supp d ∧
    ∃ t : ℝ, t ≠ 0 ∧ Q.lineAt F (Q.desk.v d) = t • D.cl := by
  obtain ⟨m,hm,_,⟨L,rfl,s,hs⟩,he⟩ := Q.costs.eff d
  let D : Stroke Q.M.gd := ⟨L.line, s, hs.inv fert.good⟩
  refine ⟨D.pull (F.trans Q.M.gdSp), ?_, (m:ℝ)⁻¹, by positivity, ?_⟩
  · rw [D.zeros_pull,Costs.supp,VDivR.supp_eq fert.good.1 hs.effective hm he,
      hs.supp fert.good.1]
    rfl
  rw [D.cl_pull,GD.linePull_trans]
  calc
    _ = ((m:ℝ)⁻¹) • (m • Q.lineAt F (Q.desk.v d)) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity)]
    _ = _ := by
      rw [lineAt,LinearMap.comp_apply,Q.H_v,← map_nsmul,←map_nsmul,he,
        Farm.cl,LinearMap.comp_apply,VDivR.cls_of]
      rfl


variable {Y : Space R.k} {I : GD Y} {j : Y ⟶ X}

omit fert [Finite σ] [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] in
lemma lineAt_trans (J : GD.Map I G j) (xs : List _) :
    (xs.map (Q.lineAt F)).map (GD.linePull J) = xs.map (Q.lineAt (J.trans F)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  symm
  exact GD.linePull_trans J F (Q.H x)

variable [ChartDimAPI R.k] [Cup.API R.k] (hv : μ.Valid)
include hv

lemma burn_push (st : Cup.Stage Q.M.special.gd G f) (dim : DimLE X n)
    (sty : Cup.Stage G I j) (dimy : DimLE Y n) (J : GD.Map I G j)
    (hj : Cart J) (w : ECy Y n) (p : Q.desk.Poly) :
    Q.burn μ F (ECy.push j w) p = Q.burn μ (J.trans F) w p := by
  induction p using Q.desk.derivs_induction with
  | derivs xs =>
    rw [burn_derivs,burn_derivs,sniff,sniff]
    split
    · rw [hv.laws.push (st.comp fert.stage) dim sty.charted dimy sty.proper J hj
        (portAt F fert xs),lineAt_trans,Category.assoc]
    · rfl
  | add _ _ i j => rw [map_add,i,j,map_add]
  | smul _ _ i => rw [map_smul,i,map_smul]

lemma burn_cut (st : Cup.Stage Q.M.special.gd G f) (dim : DimLE X n)
    (cy : Charted Y) (dimy : DimLE Y (n-1)) (cl : ClosedImm j) (J : GD.Map I G j)
    (hj : Cart J) (D : Stroke G) (hs : D.zeros ⊆ Set.range (ptMap j))
    {x t} (ht : (t : ℝ) ≠ 0) (hd : Q.lineAt F x = t • D.cl)
    (z : ECy X n) (p : Q.desk.Poly) :
    Q.burn μ F z (Q.desk.deriv x * p) =
      (t:ℂ) * Q.burn μ (J.trans F) (ECy.cap (eulerAt D.s j) (n-1) z) p := by
  have port : D.cl ∈ port G := by
    rw [← inv_smul_smul₀ ht D.cl,← hd]
    exact (port G).smul_mem _ (portAt F fert [x] _ (by simp))
  induction p using Q.desk.derivs_induction with
  | derivs xs =>
    change Q.burn μ F z (((x::xs).map Q.desk.deriv).prod) = _
    rw [burn_derivs,burn_derivs,sniff,sniff]
    simp only [show n = Q.O.fdim (x::xs).length ↔ n-1 = Q.O.fdim xs.length from by
      simp only [List.length_cons,Layer.fdim]; omega]
    split
    · rw [List.map_cons,hd, μ.cup.smul,
        hv.laws.cut (st.comp fert.stage) dim cy dimy (by omega) cl J hj D hs port
          (portAt F fert xs), lineAt_trans, Category.assoc, smul_eq_mul,Complex.ofReal_mul]
    · simp
  | add _ _ i j => rw [mul_add,map_add,i,j,map_add,mul_add]
  | smul _ _ i => rw [mul_smul_comm,map_smul,i,map_smul,mul_smul_comm]

variable {r : List Q.E} {p : Q.desk.Poly} {d : Q.E}

omit hv fert [Finite σ] [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [ChartDimAPI R.k] [Cup.API R.k] in
lemma Covers.comp (c : Q.Covers f r) (j : Y ⟶ X) : Q.Covers (j ≫ f) r := by
  intro d hd y
  rw [Category.assoc,ptMap_comp]
  exact c d hd _

omit hv [Finite σ] [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [ChartDimAPI R.k] [Cup.API R.k] in
lemma Covers.cons (c : Q.Covers f r) {x : X.Pt} (dense : Dense ({x} : Set X.Pt))
    (mem : ptMap (f ≫ Q.M.spIncl) x ∈ Q.costs.supp d) : Q.Covers f (d::r) := by
  unfold Covers; rw [List.forall_mem_cons]
  refine ⟨fun y => ?_, c⟩
  let P := ptMap (f ≫ Q.M.spIncl) ⁻¹' Q.costs.supp d
  have cl : IsClosed P := ((Q.costs.eff d).closed fert.good.1).preimage (continuous_ptMap _)
  exact (closure_minimal (Set.singleton_subset_iff.mpr (show x ∈ P from mem)) cl (dense y) : y ∈ P)

variable [ECyAPI R.k]

lemma damp_of_whole
    (h : ∀ {X : Space R.k} {n : ℤ} {G : GD X} {f : X ⟶ Q.M.special.space},
      Cup.Stage Q.M.special.gd G f → DimLE X n → Q.Covers f r → Whole X n →
      ∀ F z b, Q.burn μ (n := n) (f := f) (G := G) F z (p * b) = 0) :
    Q.Damp μ r p := by
  intro X n G f st dim c F z b
  refine Atom.whole_induction (P := fun z => Q.burn μ F z (p * b) = 0)
    st.charted dim ((st.comp fert.stage).fresh hv.fresh) z
    (burn_zero ..) (fun _ _ i j => by rw [burn_add,i,j,add_zero]) ?_
  intro Y I j hy dy wy cl J hj w
  have sty : Cup.Stage G I j :=
    ⟨hy, .of_closedImm hy st.charted cl, _,hj⟩
  rw [burn_push F fert hv st dim sty dy J hj]
  exact h (sty.comp st) dy (c.comp j) wy ..

lemma Damp.factor (h : Q.Damp μ (d::r) p) :
    Q.Damp μ r (Q.desk.deriv (Q.desk.v d) * p) := by
  apply damp_of_whole fert hv
  intro X n G f st dim c whole F z b
  obtain ⟨x,_,hx⟩ := whole
  by_cases hm : ptMap (f ≫ Q.M.spIncl) x ∈ Q.costs.supp d
  · rw [mul_comm _ p,mul_assoc]
    exact h st dim (c.cons fert hx hm) ..
  obtain ⟨D,he,t,ht,hD⟩ := wickStroke F fert d
  have airy := ((st.comp fert.stage).fresh hv.fresh).toAiry
  let j := (X.red D.zeros).ι
  let J := redMap G D.zeros
  have sty := stage_red st.charted airy D.closed D.stable
  have dense : Dense D.zerosᶜ := hx.mono (Set.singleton_subset_iff.mpr (by rw [he]; exact hm))
  have slim : Slim D.zeros (n-1) := .of_dense st.charted (by simpa using dim) D.closed dense
  have dy := slim.dim_red st.charted D.closed
  have cy : Q.Covers (j ≫ f) (d::r) := by
    unfold Covers; rw [List.forall_mem_cons]
    refine ⟨fun y => ?_, c.comp j⟩
    rw [Category.assoc,ptMap_comp]
    exact he.le ((range_red _).le (Set.mem_range_self y))
  rw [mul_assoc,
    burn_cut F fert hv st dim sty.charted dy (st.charted.red_closed D.closed)
      J (cart_red st.charted airy D.closed D.stable) D (range_red _).ge ht hD,
    h (sty.comp st) dy cy,mul_zero]


omit hv [Finite σ] [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [ChartDimAPI R.k] [Cup.API R.k] [ECyAPI R.k] in
lemma wick_dom {d e : Q.E} (i : Collapse.Dom d e) :
    Q.costs.supp d ⊆ Q.costs.supp e := by
  obtain ⟨m,l,h⟩ := i
  calc
    _ ⊆ Q.costs.supp (d+l) := by
      rw [Q.costs.supp_add fert.good.1]
      exact Set.subset_union_left
    _ ⊆ _ := by
      rw [h]; clear h
      induction m with
      | zero => rw [zero_smul,Q.costs.supp_zero fert.good.1]; exact Set.empty_subset _
      | succ m ih =>
        rw [succ_nsmul,Q.costs.supp_add fert.good.1]
        exact Set.union_subset ih le_rfl

lemma damp {r : List Q.desk.E} (h : Q.desk.ZeroOn r p) : Q.Damp μ r p := by
  induction h with
  | zero =>
    intro X n G f st dim c F z b
    rw [zero_mul,map_zero]
  | add _ _ i j =>
    intro X n G f st dim c F z b
    rw [add_mul,map_add,i st dim c,j st dim c,add_zero]
  | mul _ _ i =>
    intro X n G f st dim c F z b
    rw [mul_right_comm, mul_comm]
    exact i st dim c ..
  | @line d x hx =>
    intro X n G f st dim c F z b
    exact burn_deriv_zero F z x (hx F st.charted.reduced (c d (by simp))) b
  | empty =>
    apply damp_of_whole fert hv
    intro X n G f st dim c whole F z b
    obtain ⟨x,_⟩ := whole
    have m := c 0 (by simp) x
    rw [Q.costs.supp_zero fert.good.1] at m
    contradiction
  | @apart d e ha =>
    apply damp_of_whole fert hv
    intro X n G f st dim c whole F z b
    obtain ⟨x,_⟩ := whole
    change Disjoint (Q.costs.supp d) (Q.costs.supp e) at ha
    exact False.elim (Set.disjoint_left.mp ha (c d (by simp) x) (c e (by simp) x))
  | mono hi _ i =>
    intro X n G f st dim c F z b
    apply i st dim
    intro d hd x
    obtain ⟨e,he,h⟩ := hi d hd
    exact wick_dom fert h (c e he x)
  | cover hg _ _ i j =>
    apply damp_of_whole fert hv
    intro X n G f st dim c whole F z b
    obtain ⟨x,_,hx⟩ := whole
    obtain ⟨g,hg,h⟩ := hg
    have h := wick_dom fert h (c g hg x)
    rw [Q.costs.supp_add fert.good.1] at h
    rcases h with h | h
    · exact i st dim (c.cons fert hx h) ..
    · exact j st dim (c.cons fert hx h) ..
  | factor _ i => exact i.factor fert hv

omit hv fert

variable {θ : Q.M.Current d₀} {C : Q.M.Crop}

omit [ECyAPI R.k] [Cup.API R.k] in
lemma wick_eq_burn (mint : C.Minted d₀ θ μ) (i : C.ι) (x : Q.M.special.space.Pt)
    (hx : ptMap Q.M.spIncl x = (C.row i).center)
    (hd : HasDim x (Q.O.fdim d₀)) (p : Q.desk.Poly) :
    Q.wick C i p =
    Q.burn μ (GD.refl _) (ECy.clip {x} (Q.M.deposit d₀ θ)) p / d₀.factorial := by
  induction p using Q.desk.derivs_induction with
  | add _ _ i j => rw [map_add,i,j,map_add,add_div]
  | smul _ _ i => rw [map_smul,i,map_smul,smul_div_assoc]
  | derivs xs =>
    rw [wick_derivs Q mint.toHonest,burn_derivs,sniff]
    split
    · next he =>
        have hl : (xs.map Q.H).length = d₀ := by
          rw [List.length_map]; unfold Layer.fdim at he; omega
        have cost := mint.cost _ hl {i} {x} (by
          intro j y hy
          rw [Finset.mem_singleton,Set.mem_singleton_iff]
          constructor
          · rintro rfl
            exact ChartDimAPI.injective_pt (ChartDimAPI.closed_immersion mint.fertile.closed)
               (hy.trans hx.symm)
          · rintro rfl
            exact (mint.covers _ hd).unique hy hx)
        rw [Finset.sum_singleton] at cost
        have l : xs.map (Q.lineAt (GD.refl _)) = xs.map Q.H := by
          apply List.map_congr_left
          intro y _
          exact GD.linePull_refl (Q.H y)
        rw [l,cost,Category.id_comp, Complex.ofReal_div,Complex.ofReal_natCast]
    · next he =>
        have hl : (xs.map Q.H).length ≠ C.dim := by
          rw [List.length_map,mint.dim]; exact fun h => he (by rw [h])
        rw [mint.vanishes hl,Complex.ofReal_zero,zero_div]

theorem waxy (Q : Counter S σ) {μ : Q.O.Tax} {θ : Q.M.Current d₀} {C : Q.M.Crop}
    (mint : C.Minted d₀ θ μ) : Q.Waxy C := by
  intro r p h i hi
  have fert := mint.fertile
  have hv := mint.valid
  obtain ⟨x,hx,hd⟩ := mint.top i
  let z := ECy.clip {x} (Q.M.deposit d₀ θ)
  have ch := fert.stage.charted
  have cy := Atom.charted ch x
  have cl := Atom.closed ch x
  have push : ECy.push (Atom.inc x) (ECy.part (Atom.inc x) z) = z := by
    apply ECy.push_part_of_support ch cy cl fert.spdim
    intro y hy hdy
    have hone : y ∉ ({x} : Set _) := fun e => hy
      ((range_red _).ge (subset_closure e))
    dsimp [z]
    rw [ECy.coeff_clip ch fert.spdim _ _ _ hdy, ite_eq_right hone]
  have cart := Atom.cart ch fert.spdim (fert.stage.fresh hv.fresh) hd
  have sty : Cup.Stage _ (Atom.gd Q.M.special.gd x) (Atom.inc x) :=
    ⟨cy, .of_closedImm cy ch cl, _,cart⟩
  have dy := Atom.dim ch fert.spdim x
  have c : Q.Covers (Atom.inc x ≫ 𝟙 _) r := by
    rw [Category.comp_id]
    intro d mem y
    rw [ptMap_comp]
    let s := ptMap Q.M.spIncl ⁻¹' Q.costs.supp d
    have eff := Q.costs.eff d
    have hc : IsClosed s := (eff.closed fert.good.1).preimage (continuous_ptMap _)
    have xm : x ∈ s := by
      change ptMap Q.M.spIncl x ∈ Q.costs.supp d
      rw [hx]
      exact ((C.row i).center_mem fert.good.1 eff).mpr
        (lt_of_le_of_ne ((C.row i).eval_nonneg eff.effective) (Ne.symm (hi d mem)))
    exact closure_minimal (Set.singleton_subset_iff.mpr xm) hc
      ((range_red _).le (Set.mem_range_self y))
  have sr := Cup.Stage.refl Q.M.special.gd ch
  rw [wick_eq_burn mint i x hx hd]
  change Q.burn μ (GD.refl _) z p / d₀.factorial = 0
  rw [← push,
    burn_push _ fert hv sr fert.spdim sty dy _ cart]
  have D := damp fert hv h (sty.comp sr) dy c
    ((Atom.map _ x).trans (GD.refl _)) (ECy.part (Atom.inc x) z) 1
  rw [mul_one] at D
  rw [D,zero_div]

end Wall.Counter

end OAI.NumberTheory.Langlands.LatticeModifications
