module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.TwoTier
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.TierProof.Flatten
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Spread
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Eliminate

/-! Expansion when some counts stay at one. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


namespace TierProof

open Tip Rows

variable (L : Laws A a V)

private lemma oneCopies {N : ι → ℕ} (h : ∀ i, N i = 1) :
    ∃ e : ι ≃ Copies N, ∀ i, (e i).1 = i := by
  have hn : N = fun _ => 1 := funext h
  subst N
  exact ⟨((Equiv.sigmaEquivProd ..).trans (Equiv.prodUnique ..)).symm, fun _ => rfl⟩

private lemma mix_expand {u : κ → ι} {v : τ → ι} (he : Function.Bijective (Sum.elim u v))
    (hd : D.IsHermitian) {N : ι → ℕ} (hu : ∀ i, N (u i) = 1) (a : ℝ) :
    ∃ e : κ ⊕ Copies (N ∘ v) ≃ Copies N,
      (leaves a N D).submatrix e e = expand a (N ∘ v)
        (actual a (D.submatrix u u)) (D.submatrix u v) (D.submatrix v v) := by
  classical
  obtain ⟨g,hg⟩ := oneCopies (N := N ∘ u) hu
  let e := (Equiv.sumCongr g (Equiv.refl _)).trans (splitCopies he N)
  have e₁ i : (e (.inl i)).1 = u i := congrArg u (hg i)
  have e₂ i : (e (.inr i)).1 = v i.1 := rfl
  have iu : Function.Injective u := he.1.comp Sum.inl_injective
  have iv : Function.Injective v := he.1.comp Sum.inr_injective
  have ne i j : u i ≠ v j :=
    fun h => Sum.inl_ne_inr (he.1 (a₁ := .inl i) (a₂ := .inr j) h)
  have ne' j i : v j ≠ u i := (ne i j).symm
  refine ⟨e,?_⟩
  ext (i|i) (j|j) : 1 <;>
    simp [leaves,expand,actual,attach,base,diagonal_apply,one_apply,
      e₁,e₂,hu,iu.eq_iff,iv.eq_iff,ne,ne',hd.apply]

private lemma herm_actual (hd : Herm A D) (a : ℝ) : Herm A (actual a D) := by
  classical
  have hb : base (n := n) a ι = (1/a) • 1 := by
    ext i j : 1
    by_cases e : i=j <;> simp [base,one_apply,e,diagVal]
  unfold actual
  rw [hb]
  exact (Herm.one.smul _).add (hd.sub Herm.one)

variable [Fintype ι] (p : ι → Bool)
include L

private lemma to_slot [Fintype κ] [Fintype τ] {u : κ → ι} {v : τ → ι}
    (he : Function.Bijective (Sum.elim u v))
    (hu : ∀ i, p (u i) = false) (hv : ∀ i, p (v i) = true)
    {S : Type} {l : Filter S} {d : S → Sq n ι} {m : S → ℕ}
    (h : ∀ᶠ s in l, Herm A (d s)) (hd : Tendsto d l (𝓝 D)) (hm : Tendsto m l atTop) :
    Tendsto (fun s => V.v (leaves a (counts p (m s)) (d s))) l
      (𝓝 (V.slot a (actual a (D.submatrix u u)) (D.submatrix u v) (D.submatrix v v))) := by
  let N s := counts p (m s)
  have hsub {α β : Type} (f : α → ι) (g : β → ι) :
      Tendsto (fun s => (d s).submatrix f g) l (𝓝 (D.submatrix f g)) :=
    ((continuous_id.matrix_submatrix f g).tendsto D).comp hd
  have hd' : Tendsto (fun s => actual a ((d s).submatrix u u)) l
      (𝓝 (actual a (D.submatrix u u))) :=
    tendsto_const_nhds.add ((hsub u u).sub_const _)
  have hn : ∀ i, Tendsto (fun s => (N s ∘ v) i) l atTop := by
    simpa [N,counts,hv] using fun _ : τ => hm
  refine (L.spreading.limit ?_ hd' (hsub u v) (hsub v v)
    (N := fun s => N s ∘ v) hn).congr' ?_
  · filter_upwards [h] with s hs
    exact (herm_actual (hs.submatrix u) a).attach (fun _ _ => hs.2 ..) (hs.submatrix v)
  · filter_upwards [h] with s hs
    obtain ⟨e,he'⟩ := mix_expand he hs.1 (N := N s) (by simp [N,counts,hu]) a
    rw [← he']
    exact L.perm e (herm_leaves hs ..)

lemma mix_limit {S : Type} {l : Filter S} {d : S → Sq n ι} {m : S → ℕ}
    (h : ∀ᶠ s in l, Herm A (d s)) (hd : Tendsto d l (𝓝 D)) (hm : Tendsto m l atTop) :
    Tendsto (fun s => V.v (leaves a (counts p (m s)) (d s))) l (𝓝 (V.mix a p D)) := by
  obtain rfl | hl := l.eq_or_neBot
  · exact tendsto_bot
  have hd' := isClosed_herm.mem_of_tendsto hd h
  let u : {i // p i = false} → ι := Subtype.val
  let v : {i // ¬p i = false} → ι := Subtype.val
  have he : Function.Bijective (Sum.elim u v) :=
    (Equiv.sumCompl _).bijective
  have hu i : p (u i) = false := i.property
  have hv i : p (v i) = true := by simpa [v] using i.property
  rw [Volume.mix,(to_slot L p he hu hv (Eventually.of_forall fun _ => hd')
    tendsto_const_nhds (m := fun i => i) tendsto_id).limUnder_eq]
  exact to_slot L p he hu hv h hd hm

lemma to_mix (hd : Herm A D) :
    Tendsto (fun m => V.v (leaves a (counts p m) D)) atTop (𝓝 (V.mix a p D)) :=
  mix_limit L p (Eventually.of_forall fun _ => hd) tendsto_const_nhds tendsto_id

lemma mix_single (hd : Herm A D) : V.mix a (fun _ => false) D = V.v (actual a D) := by
  classical
  apply tendsto_nhds_unique_of_eventuallyEq (to_mix L _ hd) tendsto_const_nhds
  refine Eventually.of_forall fun m => ?_
  let N := counts (fun _ : ι => false) m
  obtain ⟨e,he⟩ := oneCopies (N := N) (fun _ => rfl)
  have hn i : N i = 1 := rfl
  change V.v (leaves a N D) = _
  rw [← L.perm e (herm_leaves hd ..)]
  congr 1
  ext i j : 1
  simp [leaves,actual,base,diagonal_apply,he,hn,one_apply]

lemma mix_lip : LocallyLipschitzOn {D : Sq n ι | Herm A D} (V.mix a p) := by
  classical
  intro X _
  obtain ⟨R,hR⟩ := exists_gt ‖X-1‖
  have hu : {D : Sq n ι | ‖D-1‖ ≤ R} ∈ 𝓝 X :=
    ((continuous_id.sub continuous_const).norm.tendsto X) (ge_mem_nhds hR)
  obtain ⟨K,hK,h⟩ := L.row_lip (ι := ι) (Fintype.card ι) R
  refine ⟨⟨K,hK⟩, _, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hu),
    LipschitzOnWith.of_dist_le_mul ?_⟩
  rintro D ⟨hd,hn⟩ E ⟨he,hn'⟩
  refine le_of_tendsto ((to_mix L p hd).dist (to_mix L p he))
    (Eventually.of_forall fun m => ?_)
  rw [leaves_eq,leaves_eq,← dist_sub_right D E 1]
  exact h (bound_many _ le_rfl) (Herm.sub hd Herm.one) (Herm.sub he Herm.one) hn hn'

lemma mix_remove [Fintype κ] [Fintype τ] (u : κ → ι) (v : τ → ι)
    (hd : Herm A D) (he : Function.Bijective (Sum.elim u v))
    (hp : ∀ i, p (v i) = true) (pc : Pos (D.submatrix v v)) :
    V.mix a p D = factor a (D.submatrix v v) *
      V.mix a (p ∘ u) (residual D u v) := by
  classical
  apply eq_of_abs_sub_le_all
  intro ε hε
  have hf := pc.factor_pos a
  obtain ⟨m,hm⟩ := eliminate_all L he (isCompact_singleton (x := D)) (by simpa) (div_pos hε hf)
  refine le_of_tendsto ((to_mix L p hd).sub
    ((to_mix L (p ∘ u) (herm_resid hd u pc)).const_mul _)).abs ?_
  filter_upwards [eventually_ge_atTop m] with k hk
  rw [leaves_eq,leaves_eq]
  exact (hm D rfl hd (counts p k) (by simp [counts,hp,hk])).trans_eq (div_mul_cancel₀ ε hf.ne')

end TierProof
end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
