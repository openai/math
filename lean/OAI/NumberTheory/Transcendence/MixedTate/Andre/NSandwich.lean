module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NNormal

/-! # The normal form is motivated, for each of the star conventions -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back

open Betti Function

variable {X Y : SP} {i j k : ℤ}
variable {c : Rule ℚ} (hc : ∀ n, c n n ≠ 0)

include hc in
lemma split_rev {L : X.H ℚ 2} (hl : HL L) (d : Rule ℚ)
    (h : i+j = 2 * X.dim) (e : 2+k = j) :
    ∃ (a : ℚ) (d' : Rule ℚ), ∀ x,
      rev d L h x = a • rev c L h x +
        cupH e L (rev d' L (by omega) (cupH rfl L x)) := by
  let m := (i-X.dim).toNat
  let a := d m m / c m m
  refine ⟨a, fun n r => d n (r-1) - a * c n (r-1), fun x => ?_⟩
  induction x using hl.ind with
  | zero => simp
  | add _ _ u v => rw [map_add, u,v]; simp only [map_add, smul_add]; abel
  | str n r hr p u hu =>
    rw [rev_str hl d h n r hr p u hu, rev_str hl c h n r hr p u hu,
      smul_smul, ← pw_succ _ _ (by omega)]
    rcases hr.lt_or_eq with hr | rfl
    · rw [rev_str hl _ _ n (r+1) hr _ u hu, map_smul, ← pw_succ _ _ (by omega)]
      simp only [Nat.add_sub_cancel, show n-(r+1)+1=n-r by omega, ← add_smul,
        add_sub_cancel]
    · rw [pw_vanish hu (r+1) (by omega), map_zero, map_zero, add_zero]
      obtain rfl : r = m := by dsimp [m]; omega
      rw [show a * c m m = d m m from div_mul_cancel₀ _ (hc m)]

variable [Kit] {allowed : (S : SP) → (X.prod S).H ℚ 2 → Prop} {L : (X.prod Y).H ℚ 2}
  {a b t : ℤ}

lemma motivated_base (hl : HL L) (p : allowed Y L)
    (h : b+t = 2*(X.prod Y).dim)
    {x y} (hx : x ∈ (X.prod Y).algebraic a) (hy : y ∈ (X.prod Y).algebraic b)
    (g : a+t = k) (e) :
    pf (X.fst Y) e (cupH g x (rev c L h y)) ∈ X.motivatedSpan c allowed i := by
  obtain rfl : t = 2*((X.prod Y).dim : ℤ) - b := by omega
  subst k
  exact Submodule.subset_span ⟨Y,a,b,x,hx,y,hy,L,p,_,rev_str hl c h,pf_isPush ..⟩

variable [AlgKit]

include hc in
lemma motivated_any {emb} (hl : Emb.Polarity emb L) (p : allowed Y L)
    (d : Rule ℚ) (h : b+t = 2*(X.prod Y).dim)
    {x y} (hx : x ∈ (X.prod Y).algebraic a) (hy : y ∈ (X.prod Y).algebraic b)
    (g : a+t = k) (e) :
    pf (X.fst Y) e (cupH g x (rev d L h y)) ∈ X.motivatedSpan c allowed i := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, t < m := ⟨t.toNat+1, by omega⟩
  induction m generalizing d a b t with
  | zero =>
    rw [(low _ _ t (by omega)).allEq (rev d L h y) 0, map_zero, map_zero]
    exact Submodule.zero_mem _
  | succ m ih =>
    obtain ⟨r,d',eq⟩ := split_rev hc (pol_hl hl) d h (show 2+(t-2) = t by omega)
    rw [eq y, map_add, map_add, map_smul, map_smul]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _
      (motivated_base (pol_hl hl) p h hx hy g e)) ?_
    rw [← even_assoc (by simp) rfl _ (show 2+a+(t-2) = k by omega)]
    have hp := Hyper.of_polarity hl
    exact ih d' _ (alg_cup hp rfl hx) (alg_cup hp rfl hy) _ (by omega)

lemma alg_box (g : a+b=k) {x y} (hx : x ∈ X.algebraic a) (hy : y ∈ Y.algebraic b) :
    box g x y ∈ (X.prod Y).algebraic k := by
  let V := (X.prod Y).algebraic k
  change x ∈ V.comap ((box g).flip y)
  refine alg_le ?_ hx
  intro S f d
  change y ∈ V.comap (box g (pf f d (one S)))
  refine alg_le ?_ hy
  intro T h e
  rw [Submodule.mem_comap, box_pf f h d e (zero_add _), one_box, pb_one]
  exact Submodule.smul_mem _ _ (alg_push _ _)

lemma alg_top (x : X.H ℚ (2 * X.dim)) : x ∈ X.algebraic _ := by
  obtain ⟨P,p⟩ := pol_exists (emb_exists X).some
  obtain ⟨r,rfl⟩ := (pol_hl p).top_span x
  exact Submodule.smul_mem _ _ (alg_pw (Hyper.of_polarity p) _ _ (alg_unit X))

include hc in
lemma N_motivated (en : X.Enough allowed) : N X i ≤ X.motivatedSpan c allowed i := by
  rw [N, Submodule.span_le]
  rintro _ ⟨Y,T,U,g,h,k,f,M,q,a,b,dk,dw,dg,rfl⟩
  obtain ⟨e,P,r,s⟩ := en.segre Y f
  obtain ⟨H,p⟩ := pol_exists e
  let top := 2 * (X.dim : ℤ)
  have ht : top + 0 = 2 * X.dim := add_zero _
  have a' : top+a = top+a := rfl
  have dxy := dim_prod X Y
  have d : top+a + b = 2 * (X.prod Y).dim := by omega
  obtain ⟨v,hv,key⟩ := W_segre p q s ht dw d a'
  obtain ⟨x,hx⟩ := (W_bijective (pol_hl p) ht).surjective (one X)
  obtain ⟨j,dj⟩ : ∃ j, (0 : ℤ) - 2*T.dim = j - 2*(X.prod Y).dim := ⟨_, (add_sub_cancel_right ..).symm⟩
  have di : j+b - 2*(X.prod Y).dim = i - 2*X.dim := by omega
  have hm := motivated_any hc s r wc d (alg_push (duo g h) dj)
    (alg_box a' (alg_top x) (alg_push k dk)) rfl di
  have fst : duo g h ≫ X.fst Y = g := SFT.pair_fst ..
  rw [← W, key, hx, map_smul, map_smul, projection _ _ _ (zero_add b),
    one_cup, pb_duo, pb_one, one_cup, pf_pf, fst] at hm
  exact (Submodule.smul_mem_iff _ hv).mp hm

end OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back
