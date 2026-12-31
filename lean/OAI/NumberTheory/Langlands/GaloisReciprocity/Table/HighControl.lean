module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Sector
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Glides.Swivel
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Contest

/-!
# Carrying the contest by sectors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open Filter Topology

variable {t : Terrain} {d : Desk t} (p : d.Pair)
  {g : Command d.F} {A : Zone t}

namespace Glides

lemma bot : Glides (d:=d) g A ⊥ ⊥ :=
  ⟨_,_,d.sf.app_bot,d.sf.app_bot,Sways.bot⟩

lemma sup {x y u v} (h : Glides g A x y) (k : Glides g A u v) :
    Glides g A (x ⊔ u) (y ⊔ v) := by
  obtain ⟨_,_,rfl,rfl,a⟩ := h
  obtain ⟨_,_,rfl,rfl,b⟩ := k
  exact ⟨_,_,d.sf.app_sup .., d.sf.app_sup .., a.sup b⟩

lemma iSup {I : Type} [Finite I] {x y : I → d.F.Single}
    (h : ∀ i, Glides g A (x i) (y i)) :
    Glides g A (⨆ i, x i) (⨆ i, y i) := by
  classical
  let := Fintype.ofFinite I
  suffices k : ∀ s : Finset I, Glides g A (s.sup x) (s.sup y) by
    simpa [Finset.sup_eq_iSup] using k Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Finset.sup_empty]; exact bot
  | insert i s _ ih => rw [Finset.sup_insert,Finset.sup_insert]; exact (h i).sup ih

lemma high (s) (hs : ∀ i ∈ s, A i (-1))
    {x y} (h : Glides g A x y) (v) :
    Tendsto (fun n => rk (p.low y ⊓ p.high (g.run n v) ⊓ sect p s)) atTop
      (𝓝 (rk (p.low x ⊓ p.high v ⊓ sect p s))) := by
  obtain ⟨x,y,rfl,rfl,h⟩ := h
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h _ (half_pos he)] with n a
  let l z := p.low (d.sf z) ⊓ sect p s
  have k : rdist (g.act n p.high (l x)) (l y) ≤ ε/2 :=
    a (highBout p s hs)
  rw [dist_comm, Real.dist_eq,inf_right_comm,inf_right_comm _ (p.high (g.run n v)),
    ← (g.act n p.high).rank, InfHomClass.map_inf,g.run_as]
  refine (abs_rk_sub_le_rdist ..).trans_lt ?_
  refine ((le_add_of_nonneg_left (rdist_nonneg ..)).trans
    (rdist_sup_add_rdist_inf ..)).trans_lt ?_
  rw [rdist_self,add_zero]
  exact k.trans_lt (half_lt_self he)

end Glides

section
variable {I J : Type} [Fintype I] [Fintype J]
  (c : t.good → J) (Z : J → Zone t)
  (zone : ∀ j i, c i = j → Z j i (-1))
include zone

lemma high_rotate (x : I → d.F.Single) (σ : J → I ≃ I)
    (h : ∀ j i, Glides g (Z j) (x i) (x (σ j i))) (v) :
    Tendsto (fun n => ∑ i, rk (p.low (x i) ⊓ p.high (g.run n v))) atTop
      (𝓝 (∑ i, rk (p.low (x i) ⊓ p.high v))) := by
  let f w j i := rk (p.low (x i) ⊓ p.high w ⊓ sect p {r | c r = j})
  have e w : ∑ i, rk (p.low (x i) ⊓ p.high w) = ∑ j, ∑ i, f w j i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => (rk_sectors p c _).symm)
  simp only [e]
  refine tendsto_finsetSum _ fun j _ => ?_
  have a : Tendsto (fun n => ∑ i, f (g.run n v) j (σ j i)) atTop (𝓝 (∑ i, f v j i)) :=
    tendsto_finsetSum _ fun i _ => (h j i).high p _ (zone j) _
  simpa only [Equiv.sum_comp] using a

lemma high_fixed (x : I → d.F.Single) (σ : J → I ≃ I)
    (h : ∀ j i, Glides g (Z j) (x i) (x (σ j i)))
    {δ} (hp : 0 < δ) {v}
    (m : ∀ y, winnings p x (⨆ i, x i) δ y ≤ winnings p x (⨆ i, x i) δ v) :
    Tendsto (fun n => rdist (g.run n v) v) atTop (𝓝 0) := by
  let z := ⨆ i, x i
  have zh j : Glides g (Z j) z z := by
    simpa only [Equiv.iSup_comp] using Glides.iSup (h j)
  have wt : Tendsto (fun n => winnings p x z δ (g.run n v)) atTop
      (𝓝 (winnings p x z δ v)) := by
    simp only [winnings,gap,p.high.rk_app,Turn.rank,inf_comm _ (p.low z)]
    refine (((high_rotate p c Z zone x σ h v).sub_const _).sub
      ((Tendsto.const_sub _ ?_).const_mul _)).add_const _
    simpa using high_rotate p c Z zone (fun _ : Unit => z) (fun _ => Equiv.refl _)
      (fun j _ => zh j) v
  let s := winnings p x z δ
  have b : Tendsto (fun n => √(2*(s v - s (g.run n v)) / δ)) atTop (𝓝 0) := by
    simpa [s] using (((wt.const_sub (winnings p x z δ v)).const_mul 2).div_const δ).sqrt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b (fun _ => rdist_nonneg ..)
    (fun _ => Real.le_sqrt_of_sq_le ((le_div_iff₀' hp).mpr
      (stable _ _ hp m (Turn.rank ..))))
end

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
