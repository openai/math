/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Forge.Lump
public import OAI.NumberTheory.RankCircuits.VF.Forge.Spin
public import OAI.NumberTheory.RankCircuits.VF.Forge.Four

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096


abbrev pit (z : Archive) := z.paramsAt .main z.Spect

variable {z : Archive} {P : Band z}

theorem price_stem (P : Band z) :
    z.main.price (stem z P) ≤ (pit z).price P :=
  div_le_div_of_nonneg_right ((stem_clone z).price P) (by xtrop only [])

theorem spin_four (ok : (pit z).OK P) (cheap : (pit z).ht P ≤ bit / 2) :
    ∃ a b c d : Spin z, P = (a.P + b.P) + (c.P + d.P) := by
  let good (A : Band z) :=
    NF.OK A ∧ NF.ht A ≤ NF.ht P + 1 ∧ ∃ B : Band z, NF.OK B ∧ B * A = 1
  have even := z.even
  unfold Even at even
  have f := (pit z).finite
  obtain ⟨A,B,C,D,a,b,c,d,e⟩ : ∃ A B C D : Band z,
      good A ∧ good B ∧ good C ∧ good D ∧ P = (A + B) + (C + D) := by
    unfold good
    standardize with f even ok
    classical
    let := @Fintype.ofFinite _ f
    exact Four.four even P ok
  have pay (T : Band z) (h : good T) : cost z T ≤ bit := by
    change NF.ht P / z.main.n ≤ _ at cheap
    unfold cost
    xtrop only [cheap,h.2.1]
  exact ⟨⟨_,a.1,pay A a,a.2.2⟩,⟨_,b.1,pay B b,b.2.2⟩,
    ⟨_,c.1,pay C c,c.2.2⟩,⟨_,d.1,pay D d,d.2.2⟩,e⟩

@[trop_unfold] abbrev notch := (Q 38000100)⁻¹
@[trop_unfold] abbrev chip := (Q 38000200)⁻¹

private theorem base (z : Archive) :
    ∃ m, 0 < m ∧ (pit z).logSize m =ₐ[(pit z).G.v] notch := by
  let e := (pit z).step (pit z).q notch
  refine ⟨(pit z).q.nat ^ e, ?_, ?_⟩
  · generalize (pit z).q = p
    standardize
    exact pow_pos p.property.pos _
  rw [Params.logSize_power]
  unfold e
  xtrop

@[internal] def ray (z : Archive) (A B : Band z) (n : ℕˢ) :=
  A + (pit z).natMat n * B

private theorem digit (ok : (pit z).OK P) {N : ℕˢ} (n : 0 < N) :
    ∃ A B : Band z, P = ray z A B N ∧ (pit z).OK A ∧ (pit z).OK B ∧
      NF.ht A ≤ hlog (hcard z.Spect) + (hlog z.k.dg + z.k.kitCost z.staff.kit + hlog N) ∧
      NF.ht B ≤ max 0 (max (NF.ht P) (NF.ht A) + 1 - hlog N) := by
  have f := (pit z).finite
  have j := (pit z).nonempty
  simp only [ray,Params.natMat]
  generalize z.staff.kit = k
  standardize with f j n ok
  let := @Fintype.ofFinite _ f
  let := j
  obtain ⟨A,B,e,h⟩ := Lump.lump k N n P ok
  classical
  exact ⟨A,B, by rw [smul_mul_assoc,one_mul B]; exact e, h⟩

abbrev rays := QN 39000000

theorem small_log (z : Archive) {i} (h : i < rays) :
    (pit z).logSize i ≺ chip := by
  have v : (i : ℝˢ) < Q 39000000 := by rw [← QN_cast]; exact_mod_cast h
  have r : 0 ≤ hlog i ∧ hlog i ≤ i := by
    standardize
    rcases Nat.eq_zero_or_pos i with rfl|h
    · simp
    · exact ⟨Real.log_nonneg (by exact_mod_cast h),Real.log_le_self (by positivity)⟩
  xtrop only [v,r]

theorem emit (ok : (pit z).OK P) (big : bit / 2 < (pit z).ht P) :
    ∃ A B : Band z, ∃ N, P = ray z A B N ∧ (pit z).logSize N ≤ bit ∧
      (pit z).OK A ∧ (pit z).OK B ∧
      (pit z).ht A ≤ (pit z).ht P ∧ (pit z).ht B ≤ (pit z).ht P ∧
      ∀ i, i < rays → (pit z).ht (ray z A B i) ≤ (pit z).ht P - chip := by
  obtain ⟨N,n,e⟩ := base z
  obtain ⟨A,B,p,a,b,x,y⟩ := digit ok n
  have x' : (pit z).ht A ≤ (pit z).ht P - 2 * chip := by
    unfold Params.ht at *
    xtrop only [e,x,big]
  have y' : (pit z).ht B ≤ (pit z).ht P - 2 * chip := by
    unfold Params.ht at *
    xtrop only [e,big,x',y]
  refine ⟨A,B,N,p,by xtrop only [e],a,b,by xtrop only [x'],by xtrop only [y'],fun i h => ?_⟩
  unfold ray
  xtrop only [x',y',small_log z h]

end OAI.NumberTheory.RankCircuits.VF.Forge
