module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Offer
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Arc
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Centered

/-! # Finite offers from an arc -/

@[expose] public section

noncomputable section
open Set Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open Duty

open Salary

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]
  {D : Duty s.Pair (Worth.Mask S) Λ}

private lemma grid (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ J : Finset ℝ, ∀ x ∈ Icc 0 C,
      (∃ y ∈ J, y ∈ Icc 0 x ∧ x-y ≤ δ) ∧
      (∃ z ∈ J, z ∈ Icc x C ∧ z-x ≤ δ) := by
  obtain ⟨v,hv⟩ := (isCompact_Icc (a := 0) (b := C)).elim_finite_subcover
    (fun y => Ioo y (y+δ)) (fun _ => isOpen_Ioo)
    (fun x _ => mem_iUnion.mpr ⟨x-δ/2,by constructor <;> linarith⟩)
  refine ⟨v.image (fun y => max 0 y) ∪ v.image (fun y => min C (y+δ)), ?_⟩
  intro x hx
  obtain ⟨y,k,hy⟩ := mem_iUnion₂.mp (hv hx)
  refine ⟨⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ k),
    ⟨le_max_left .., max_le hx.1 hy.1.le⟩,?_⟩,
    ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ k),
      ⟨le_min hx.2 hy.2.le,min_le_left ..⟩,?_⟩⟩
  · linarith [le_max_right 0 y, hy.2]
  · linarith [min_le_right C (y+δ), hy.1]

variable {d : Bool} {a cap : ℝ} {c : Worth.Mask S} {f g : s.Pair → ℝ}

/-- Patches about z's. -/
private def patch (d : Bool) (Z : Set s.q.Pair) (H : ℝ) : Set s.Pair :=
  pick s d ⁻¹' {x | ∃ z ∈ Z, SameBall s.q x z H}

private lemma low
    (wood : D.Wood (pick s d))
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hc : 0 ≤ cap)
    {b : ℝ} (hb : b ≤ 0) (U : Set s.q.Pair) :
    EndOffer D f g c a cap (pick s d ⁻¹' U) b :=
  ⟨hb.trans hc, fun x _ => hb.trans (hf x), wood _ _,
    fun t _ => ⟨t,⟨le_rfl,le_max_left ..⟩, fun x _ => by simpa using hb.trans (hg x)⟩⟩

private def group (Z : ℝ → Set s.q.Pair) (δ H : ℝ) : Set s.q.Pair :=
  {z | ∃ y ∈ Ioc 0 H, H-y ≤ δ ∧ z ∈ Z y}

private lemma distribute
    (center : Centered D) (wood : D.Wood (pick s d))
    (hf : 0 ≤ f) (hg : 0 ≤ g) (ha : 0 ≤ a)
    {u k C : ℝ} (hu : 0 ≤ u) (hk : 0 ≤ k)
    (hc : 0 ≤ cap) (cu : u*C ≤ cap) (ck : k*C ≤ cap)
    {Z : ℝ → Set s.q.Pair}
    (high : ∀ y ∈ Ioc 0 C, ∀ x ∈ patch d (Z y) y,
      u*y ≤ f x ∧ ∀ t > 0, k*y ≤ t → x ∈ D.fits c t → (u+a*k)*y ≤ g x)
    (full : ∀ ε > 0, ∀ x, 0 < f x →
      ∃ y ∈ Ioc 0 C, ∃ h ∈ Ioc 0 y, x ∈ patch d (Z y) h ∧ f x ≤ u*h+ε) :
    Offers D f g c a cap := by
  classical
  intro ε hε
  have v : 0 ≤ u+a*k := by positivity
  obtain ⟨δ,hδ,small⟩ : ∃ δ > 0, (u + (u+a*k))*δ ≤ ε/2 := by
    let b := u + (u+a*k) + 1
    have : 0 < b := by unfold b; positivity
    refine ⟨ε/2/b, by positivity, ?_⟩
    conv_rhs => rw [← mul_div_cancel₀ (ε/2) this.ne']
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  obtain ⟨J,grid⟩ := grid C hδ
  let I := (J.product J).filter (fun p => p.1 ∈ Ioc 0 C ∧ p.2 ∈ Icc 0 p.1)
  let l := -((u+a*k)*δ)
  have l0 : l ≤ 0 := neg_nonpos.mpr (mul_nonneg v hδ.le)
  let coin (p : ℝ × ℝ) := (patch d (group Z δ p.1) p.2,u*p.2+l)
  let free : Set s.Pair × ℝ := (pick s d ⁻¹' univ,0)
  refine ⟨insert free (I.image coin), ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | ih
    · exact .inl (low wood hf hg hc le_rfl univ)
    obtain ⟨⟨H,h⟩,hp,rfl⟩ := Finset.mem_image.mp ih
    obtain ⟨hH,hh⟩ := (Finset.mem_filter.mp hp).2
    refine .inr ⟨patch d (group Z δ H), h,H,u,l, hh,rfl,rfl,
      low wood hf hg hc l0 _,?_, fun t ht =>
        (eventually_le_atBot 0).mono (fun _ h => center d c t ht _ _ h)⟩

    have cover (x) (hx : x ∈ patch d (group Z δ H) H) :
        ∃ y ∈ Ioc 0 C, y ≤ H ∧ H-y ≤ δ ∧ x ∈ patch d (Z y) y := by
      obtain ⟨z,⟨y,hy,m,hz⟩,s⟩ := hx
      exact ⟨y,⟨hy.1,hy.2.trans hH.2⟩,hy.2,m,z,hz,s.mono hy.2⟩
    refine ⟨(add_le_of_nonpos_right l0).trans
      ((mul_le_mul_of_nonneg_left hH.2 hu).trans cu), ?_, wood _ _, ?_⟩
    · intro x hx
      obtain ⟨y,hy,_,m,n⟩ := cover x hx
      refine le_trans ?_ (high y hy x n).1
      unfold l
      linarith only [mul_le_mul_of_nonneg_left m hu,
        mul_nonneg (mul_nonneg ha hk) hδ.le]
    · intro t ht
      refine ⟨max t (k*H), ⟨le_max_left .., max_le_max le_rfl
        ((mul_le_mul_of_nonneg_left hH.2 hk).trans ck)⟩, ?_⟩
      intro x hx
      obtain ⟨y,hy,yH,m,n⟩ := cover x hx.1
      refine le_trans ?_ ((high y hy x n).2 _ (ht.trans_le (le_max_left ..))
        (le_max_of_le_right (mul_le_mul_of_nonneg_left yH hk)) hx.2)
      have t' : max t (k*H) - t ≤ k*H :=
        sub_le_iff_le_add.mpr <| max_le (le_add_of_nonneg_left (mul_nonneg hk hH.1.le))
          (le_add_of_nonneg_right ht.le)
      unfold l
      linarith only [mul_le_mul_of_nonneg_left m v, mul_le_mul_of_nonneg_left t' ha]
  · intro x
    rcases le_or_gt (f x) 0 with z|z
    · exact ⟨_, Finset.mem_insert_self .., mem_univ _, z.trans (le_add_of_nonneg_right hε.le)⟩
    obtain ⟨y,hy,w,hw,⟨center,hz,box⟩,pay⟩ := full (ε/2) (by positivity) x z
    obtain ⟨H,mH,le,r⟩ := (grid y ⟨hy.1.le,hy.2⟩).2
    obtain ⟨h,mh,b,n⟩ := (grid w ⟨hw.1.le,hw.2.trans hy.2⟩).1
    refine ⟨coin (H,h), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mH,mh⟩,
        ⟨hy.1.trans_le le.1,le.2⟩,b.1,b.2.trans (hw.2.trans le.1)⟩)),
      ⟨center, ⟨y,⟨hy.1,le.1⟩,r,hz⟩,box.mono b.2⟩, ?_⟩
    dsimp [coin,l]
    linarith only [pay,small,mul_le_mul_of_nonneg_left n hu]

variable {Ω b : Worth.Mask S}
  {r o : s.q.Pair → ℝ} {Z : ℝ → Set s.q.Pair}

lemma Bow.offers (h : Bow s a r o d (↑(Ω ⊓ b) : Set _) Z)
    (sane : s.Sane) (ha : 0 ≤ a)
    (fits : D.fits = fit s Ω) (center : Centered D)
    (wood : D.Wood (pick s d))
    (fr : f = r ∘ pick s d) (go : g = o ∘ pick s (!d))
    (hf : 0 ≤ f) (hg : 0 ≤ g) :
    Funds D f g a b := by
  obtain ⟨u,θ,C,hu,pos,high,full⟩ := h
  use max 0 (max (u*C) (θ⁻¹*C))
  intro c cb
  refine distribute center wood
    hf hg ha hu (inv_nonneg.mpr pos.le)
    (le_max_left ..) (le_max_of_le_right (le_max_left ..))
    (le_max_of_le_right (le_max_right ..)) (Z := Z) ?_ ?_
  · rintro y hy x ⟨z,hz,box⟩
    obtain ⟨left,right⟩ := high y hy z hz _ box
    rw [fr]
    refine ⟨left, ?_⟩
    intro t ht le fit'
    rw [fits] at fit'
    obtain ⟨p,hp,link⟩ := fit'.resolve_left (not_le_of_gt ht)
    rw [show (u+a*θ⁻¹)*y = u*y+a*(y/θ) by ring, go]
    apply right p ((inf_le_inf_left Ω cb) hp)
    have down := link.down (show y/θ ≤ t by rw [div_eq_inv_mul]; exact le) sane.native
    cases d <;> exact down
  · intro ε hε x
    rw [fr]
    intro hx
    obtain ⟨y,hy,z,hz,w,hw,k,pay⟩ := full ε hε _ hx
    exact ⟨y,hy,w,hw,⟨z,hz,k⟩,pay⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
