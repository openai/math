/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Square.WC.Budget

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Glissando


open NSA Growth Square Curve Curve.Bundle HX HX.Obj

set_option synthInstance.maxSize 4096

variable {G σ : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y : C.Obj} {X' Y' Y₀ : HPrime → H.Obj}

theorem refund_lower [W.Sound] (a : W.Bundle X X') (b : W.Bundle Y Y') (f : X ⟶ₕ Y)
    (U : X.Sub) (V : Y.Sub) {p : HPrime} (hp : p ∈ t.primes) :
    (b.red p (f.image U ⊔ V)).leak (b.red p (f.image U) ⊔ b.red p V) ≤ a.refund b f U V p := by
  unfold refund
  refine Sub.leak_anti_right _ (sup_le_sup ?_ le_rfl)
  exact (a.spec_snd b hp).red_maps (by simp)

theorem projection_bound {A B : H.Obj} (f : A ⟶ₕ B) (U R V : A.Sub) :
    (f.image U).dim - (f.image V).dim - (f.image R).leak (f.image V) ≤
      U.leak (R ⊔ V) := by
  refine le_trans ?_ (f.leak_image_le ..)
  rw [f.image_sup, Sub.leak_eq]
  cash only [Sub.dim_le_add_leak (f.image U) (f.image R ⊔ f.image V)]

variable [C.Compact] [W.Graded]

/-- A rebate upper bound with a cheap twist of the target. -/
theorem rebate_upper
    {a : W.Bundle X X'} {b : W.Bundle Y Y'} {b₀ : W.Bundle Y Y₀}
    {i : ∀ p, Y₀ p ⟶ₕ Y' p} {f : X ⟶ₕ Y}
    {D : ℝˢ} {U : X.Sub} {V : Y.Sub}
    (md : σ.Mod D) (cost : a.Budget σ b f D) (sh : b.Shrink b₀ i)
    (xa : ∀ L, (a.d L : ℝˢ) ≤ₐ[σ.v] D) (xb : ∀ L, (b₀.d L : ℝˢ) ≤ₐ[σ.v] D)
    (ua : -D ≤ₐ[σ.v] (a.d U : ℝˢ)) (vb : -D ≤ₐ[σ.v] (b₀.d V : ℝˢ)) :
    a.rebate b f U V ≤ₐ[G.res σ.v] 5 * G.res D + (b.fee i (f.pass U V) - b.fee i V) := by
  have mb := (sh.mod_degree V).mp (by trop only [md,cost,vb,xb V])
  have md' : t.r.Mod D := md.mono cost.1
  have ma : t.r.Mod (a.d U) := by trop only [md,cost,ua,xa U]
  have mp : t.r.Mod (b.d (f.pass U V)) := by
    rtrop only [md,cost,cost.grade U V,ma,mb,b.d_upper (f.pass U V),xa (f.stop U V)]
  have h := a.grade_rebate b f U V ma mb (cost.afford md')
  rtrop only [md,cost,ua,vb,h,t.gaps,sh.degree mb,sh.degree mp,
    xa (f.stop U V),xb (f.pass U V)]

end OAI.NumberTheory.RankCircuits.Glissando
