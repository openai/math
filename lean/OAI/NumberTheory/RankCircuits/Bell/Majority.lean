module
-- OAI.NumberTheory.EllipticRank: adapt to sparse schedules; remove batch-instantiated corollaries
public import OAI.NumberTheory.RankCircuits.Marker.Realizes
public import OAI.NumberTheory.RankCircuits.NSA.RAvg

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Igneous
open NSA Growth ScaleSeq
open scoped Rack

private theorem errorTrap {U V : Type} [Finite U] [Finite V] [Nonempty U] [Nonempty V]
    (p : U → Prop) (f : U × V → ℝ) (z : ℝ) :
    letI := Fintype.ofFinite (U × V)
    ∃ i j e, (e = 0 ∨ (p i.1 ∧ e = |f i - z|)) ∧
      |(FProb.uniform Finset.univ Finset.univ_nonempty).eval f - z| ≤
        e + (Nat.card {x // ¬ p x} : ℝ) / Nat.card U * |f j - z| := by
  classical
  let := Fintype.ofFinite U
  let := Fintype.ofFinite V
  let d x := |f x - z|
  let e (x : U × V) := if p x.1 then d x else 0
  obtain ⟨i,hi⟩ := Finite.exists_max e
  obtain ⟨j,hj⟩ := Finite.exists_max d
  refine ⟨i,j,e i, by unfold e; split <;> simp_all [d], ?_⟩
  have he (x : U × V) :
      |f x - z| ≤ e i + if ¬ p x.1 then d j else 0 := by
    apply le_trans _ (add_le_add_left (hi x) _)
    unfold e
    split
    · rename_i h; simp [d]
    · rename_i h; simpa [h] using hj x
  have ft : Fintype.ofFinite (U × V) = (inferInstance : Fintype (U × V)) := Subsingleton.elim ..
  rw [FProb.eval_uniform,ft,Finset.card_univ]
  rw [div_sub' (by positivity), abs_div, abs_of_pos (by positivity : 0 < (Fintype.card (U × V) : ℝ)),
    div_le_iff₀ (by positivity)]
  rw [show (Fintype.card (U × V) : ℝ) * z = ∑ _ : U × V, z by simp, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun x _ => he x)).trans_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const,Fintype.sum_prod_type_right]
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul, Finset.card_univ,
    Fintype.card_prod,Nat.card_eq_fintype_card,Fintype.card_subtype]
  unfold d
  push_cast
  field_simp

variable {I : Obj.{0}} [hf : HFinite I] [hn : Nonempty I] [nt : Nonempty Tile]

private theorem trap (p : IPred Tile) (f : (Tile ×ᵢ I) ⟶ᵢ ℝˢ) (z : ℝˢ) :
    ∃ i j e, (e = 0 ∨ (ifst i ∈ p ∧ e = |f i - z|)) ∧
      |heval (HDist.measure (HDist.unif _)) f - z| ≤
        e + badRatio p * |f j - z| := by
  standardize with hf hn nt
  have t := errorTrap p f z
  rw [Nat.card_fin] at t
  exact t

/-- A ravg is approximated if good tiles have a common approximation,
even without an explicit bad-tile bound here as `expJ 10000` dominates `topS`. -/
theorem MostTiles.ravg_approx [Testable (Tile ×ᵢ I)] {P} (h : MostTiles P)
    {a z : ℝˢ} (f : (Tile ×ᵢ I) → topS.R)
    (ha : topS.Mod a) (hz : topS.Mod z)
    (good : ∀ i, P (ifst i) → (f i).val =ₐ[a] z)
    (lf : Legal f := by legal) :
    (ravg f).val =ₐ[a] z := by
  obtain ⟨p,small,on⟩ := h
  obtain ⟨v,s⟩ := lf.approxRes
  obtain ⟨i,j,e,err,w⟩ := trap p v z
  have m : e ≺ₐ[a] 1 := by
    rcases err with t | ⟨ip,t⟩
    · trop
    · trop only [ha,t,s i,good i (on _ ip)]
  have d := reval_approx (f:=f) (g:=v) (HDist.measure (HDist.unif _)) (by legal) s
  unfold ravg rexpect
  rtrop only [ha,hz,w,m,d,s j,small]

end Igneous
end OAI.NumberTheory.RankCircuits
