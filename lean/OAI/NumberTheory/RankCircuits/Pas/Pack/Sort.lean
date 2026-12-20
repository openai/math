/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Pack.Parcel

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.View g}
variable {z : g.R} {S I : Obj.{0}} [HIdx S]
variable {b : Board S V.carrier} {X : (S ⟶ᵢ I) → V.Pt}

namespace Packed
variable (hx : Packed z b X)
include hx

lemma rotate (σ : HPerm S) (d : S ⟶ᵢ I) :
    (V.act (b.rot σ) (X d)).d₁ (X (hrotate σ d)) ≺ₐ[z] 1 := by
  have k (τ : HPerm S) (e : S ⟶ᵢ I) :
      (V.act (b.rot τ) (X e)).owe (X (hrotate τ e)) 0 ≺ₐ[z] 1 := by
    rw [Arena.Obj.act_eq, ← Arena.Obj.leak_eq_owe, hx.covers.rot_hom]
    exact hx.follows (zHt_rot _) (fits_hrotate _ _)
  have l := k σ⁻¹ (hrotate σ d)
  rw [hrotate_symm, hx.covers.rot_inv, Arena.Obj.act_inv,
    ← (V.act (b.rot σ)).owe] at l
  simp only [Arena.Obj.Iso.apply_inv_apply] at l
  unfold Arena.Pt.d₁
  trop only [l, k σ d]

private lemma sort_leak (P : zMat S) (k : zHt P = 0)
    (d e d' e' : S ⟶ᵢ I) (hd : Fits P d d') (he : Fits P e e') :
    (X d ⊓ X e).leak (b.seat P) (X d' ⊓ X e') ≺ₐ[z] 1 ∧
    (X d ⊔ X e).leak (b.seat P) (X d' ⊔ X e') ≺ₐ[z] 1 := by
  trop only [hx.follows k hd, hx.follows k he,
    (X d).leak_sort (b.seat P) (X d') (X e) (X e')]

lemma splice (c : Swatch S) (d e : S ⟶ᵢ I) :
    (X d ⊓ X e).d₁ (X (hsplice c d e) ⊓ X (hsplice c e d)) ≺ₐ[z] 1 ∧
    (X d ⊔ X e).d₁ (X (hsplice c d e) ⊔ X (hsplice c e d)) ≺ₐ[z] 1 := by
  have sum {P Q : V.Pt}
      (h : P.leak (b.mask c) Q ≺ₐ[z] 1)
      (k : P.leak (b.mask (toggle c)) Q ≺ₐ[z] 1) :
      P.owe Q 0 ≺ₐ[z] 1 := by
    rw [← Arena.Pt.leak_id, show HX.Hom.id _ = _ from (hx.covers.mask_add_toggle c).symm]
    trop only [h,k,P.leak_add (b.mask c) Q (b.mask (toggle c))]
  have one (a b' : S ⟶ᵢ I) :
      (X a ⊓ X b').owe (X (hsplice c a b') ⊓ X (hsplice c b' a)) 0 ≺ₐ[z] 1 ∧
      (X a ⊔ X b').owe (X (hsplice c a b') ⊔ X (hsplice c b' a)) 0 ≺ₐ[z] 1 := by
    have h := hx.sort_leak _ (zHt_mask _) _ _ _ _
      (fits_splice c a b') (fits_splice c b' a)
    rw [inf_comm (X b'), sup_comm (X b')] at h
    have k := hx.sort_leak _ (zHt_mask _) _ _ _ _
      (fits_toggle c a b') (fits_toggle c b' a)
    exact ⟨sum h.1 k.1, sum h.2 k.2⟩
  have k := one (hsplice c d e) (hsplice c e d)
  rw [hsplice_twice,hsplice_twice] at k
  unfold Arena.Pt.d₁
  trop only [one d e,k]

variable [Nonempty S] [Testable S]

/-- Packing identity for a Lipschitz, invariant valuation. -/
theorem valuation (F : V.Pt → g.R) (lf : Legal F)
    (mv : ∀ (u : V.Aut) p, F (u p) = F p)
    (sort : ∀ p q, F p + F q = F (p ⊓ q) + F (p ⊔ q))
    (lip : ∀ {p q : V.Pt} {r s}, p.box r → q.box s →
      |F p - F q| ≤ (1+|r|+|s|) * p.d₁ q)
    (d : S ⟶ᵢ I) :
    F (X d) =ₐ[z] rexpect (HDist.unif S) (fun i => F (X (iconst S (d i)))) := by
  have lx := hx.reg
  refine pack (F := fun e => F (X e)) hx.log (by legal) ?_ ?_ d
  · intro σ e
    obtain ⟨r,m,k⟩ := hx.bound e
    obtain ⟨s,n,l⟩ := hx.bound (hrotate σ e)
    have h := lip (((V.act (b.rot σ)).box _ _).mpr k) l
    rw [mv] at h
    trop only [h,m,n,hx.rotate σ e]
  · intro c a b'
    rw [sort,sort (X a)]
    have box (d e : S ⟶ᵢ I) : ∃ r, r ≼ₐ[z] 1 ∧
        (X d ⊓ X e).box r ∧ (X d ⊔ X e).box r := by
      obtain ⟨r,m,k⟩ := hx.bound d
      obtain ⟨s,n,l⟩ := hx.bound e
      exact ⟨max r s, by trop only [m,n], by constructor <;> flat (X d) (X e) using k,l <;> cash⟩
    obtain ⟨r,m,hi,hs⟩ := box a b'
    obtain ⟨s,n,ki,ks⟩ := box (hsplice c a b') (hsplice c b' a)
    trop only [m,n,lip hi ki, lip hs ks, hx.splice c a b']

theorem tr (d : S ⟶ᵢ I) :
    (X d).tr =ₐ[z] rexpect (HDist.unif S) (fun i => (X (iconst S (d i))).tr) := by
  refine hx.valuation Arena.Pt.tr (by legal) (by simp) ?_ ?_ d
  · exact fun p q => (p.tr_inf_add_tr_sup q).symm
  · intros p q r s _ _
    exact (p.abs_tr_sub_le_d₁ q).trans (le_mul_of_one_le_left
      (p.d₁_nonneg q) (by linarith [abs_nonneg r, abs_nonneg s]))

theorem norm_sq (d : S ⟶ᵢ I) :
    (X d).norm ^ 2 =ₐ[z] rexpect (HDist.unif S) (fun i => (X (iconst S (d i))).norm ^ 2) := by
  refine hx.valuation (fun p => p.norm ^ 2) (by legal) (by simp) ?_ ?_ d
  · intro p q; flat p q; cash
  · intro p q r s h k
    rw [abs_le]
    constructor <;> flat p q using h,k with x y <;> cash [x+y,x-y]

variable {Y : (S ⟶ᵢ I) → V.Pt} (hy : Packed z b Y)
include hy

theorem owe {t : g.R} (ht : t ≼ₐ[z] 1) (d : S ⟶ᵢ I) :
    (X d).owe (Y d) t =ₐ[z] rexpect (HDist.unif S)
      (fun i => (X (iconst S (d i))).owe (Y (iconst S (d i))) t) := by
  have lx := hx.reg; have ly := hy.reg
  simp only [Arena.Pt.owe_eq, rexpect]
  rw [reval_sub (G := g) (HDist.measure (HDist.unif S)) (by legal) (by legal)]
  rw [← rexpect, ← rexpect]
  trop only [((hx.shift ht).sup hy).tr d, hy.tr d]

theorem d₁ (d : S ⟶ᵢ I) :
    (X d).d₁ (Y d) =ₐ[z] rexpect (HDist.unif S)
      (fun i => (X (iconst S (d i))).d₁ (Y (iconst S (d i)))) := by
  have lx := hx.reg; have ly := hy.reg
  simp only [Arena.Pt.d₁, rexpect]
  rw [reval_add (G := g) (HDist.measure (HDist.unif S)) (by legal) (by legal), ← rexpect, ← rexpect]
  have m : 0 ≼ₐ[z] 1 := by trop only
  trop only [hx.owe hy m d, hy.owe hx m d]

theorem d_sq (d : S ⟶ᵢ I) :
    (X d).d (Y d)^2 =ₐ[z] rexpect (HDist.unif S)
      (fun i => (X (iconst S (d i))).d (Y (iconst S (d i)))^2) := by
  have lx := hx.reg; have ly := hy.reg
  let μ := HDist.measure (HDist.unif S)
  have dd (p q : V.Pt) : p.d q ^ 2 = 2 * (p.norm ^ 2 + q.norm ^ 2) - (p+q).norm ^ 2 := by
    flat p q; cash
  simp only [dd,rexpect]
  rw [reval_sub (G:=g) μ (by legal) (by legal),
    reval_mul (G:=g) μ 2 (by legal), reval_add (G:=g) μ (by legal) (by legal)]
  unfold μ
  rw [← rexpect, ← rexpect, ← rexpect]
  trop only [hx.norm_sq d, hy.norm_sq d, (hx.add hy).norm_sq d]

theorem tail_sq {t : g.R} (ht : t ≼ₐ[z] 1) (d : S ⟶ᵢ I) :
    (X d).tail (Y d) t ^ 2 =ₐ[z] rexpect (HDist.unif S)
      (fun i => (X (iconst S (d i))).tail (Y (iconst S (d i))) t ^ 2) :=
  ((hx.shift ht).sup hy).d_sq hy d

end Packed
end OAI.NumberTheory.RankCircuits.Pas
