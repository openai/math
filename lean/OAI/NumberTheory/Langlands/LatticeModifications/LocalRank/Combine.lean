module

public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Zipper

/-!
# Combining coupons
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank

open Filter FieldSetup Venue.Pose

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I} {r : Station I l y}
    {A : Badges} {b : Bouquet r}

    {i : I} {B D : Badges}
    (h : CatWords A B D) (dis : Disjoint A.slots B.slots)

private lemma depths_prod (A : Badges) :
    (∏ k, b.z A k) = ∏ j ∈ A.slots, ∏ k, (b.slot j).z k := by
  rw [Fintype.prod_prod_type]
  exact Finset.prod_coe_sort _ (fun j => ∏ k, (b.slot j).z k)

include h dis
private lemma model_zip
    (ha : ∀ i, 0 < b.z A i) (hb : ∀ i, 0 < b.z B i) (hd : ∀ i, 0 < b.z D i)
    {μ ν δ : ℝ} (hm : 0 ≤ μ) (hv : 0 ≤ ν) (hδ : 0 ≤ δ) (eq : μ*ν = δ) (x) :
    (model ha hm).duo (model hb hv) x = (model hd hδ).tune x := by
  subst δ
  unfold model Melody.boxSong
  rw [Melody.duo_anthem, Melody.tune_anthem, Melody.tune_anthem,
    depths_prod, depths_prod, depths_prod]
  unfold Bouquet.area
  rw [← h.cover_slots, Finset.prod_union dis, Finset.prod_union dis,
    div_mul_div_comm, mul_mul_mul_comm μ]
  simp [Pegboard, Finset.card_union_of_disjoint dis, add_mul]

private lemma domain_zip (ha : b.Ready U A) (hb : b.Ready U B) {u x y}
    (hx : x ∈ b.domain A u true i) (hy : y ∈ b.domain B u true i) :
    zip h x y ∈ b.domain D u true i := by
  have p := zip_left h x y
  have q := zip_right h x y dis
  constructor
  · intro c hc
    rw [← h.eq,Finset.mem_union] at hc
    rcases hc with a|b
    · rw [p.offset _ a]
      exact hx.1 _ a
    rw [q.offset _ b]
    exact hy.1 _ b
  rintro ⟨k,hk⟩
  rcases Finset.mem_union.mp (h.cover_slots.ge hk) with hk|hk
  · rw [p.pair ⟨k,hk⟩, p.offset _ (Badges.mem_atSlot.mp (ha k hk).fast.1).1]
    exact hx.2 ⟨k,hk⟩
  rw [q.pair ⟨k,hk⟩, q.offset _ (Badges.mem_atSlot.mp (hb k hk).fast.1).1]
  exact hy.2 ⟨k,hk⟩

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}

private lemma funded (ha : b.Ready U A) (hb : b.Ready U B) {u K L}
    {s : Finset (r.poses A i)} {t : Finset (r.poses B i)}
    (hs : Funding f b u K s) (ht : Funding f b u L t) :
    Funding f b u (K*L) (zipped h s t) := by
  classical
  constructor
  · intro z hz
    obtain ⟨⟨x,y⟩,hy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hy
    exact domain_zip h dis ha hb (hs.where_ x hx) (ht.where_ y hy)
  have cd : ((zipped h s t).card : ℝ) ≤ s.card * (t.card : ℝ) := by
    exact_mod_cast (show (zipped h s t).card ≤ _ from
      Finset.card_image_le.trans_eq (Finset.card_product ..))
  refine (mul_le_mul_of_nonneg_right cd (quota_pos ..).le).trans ?_
  have mul : r.quota ⊤ D i = r.quota ⊤ A i * r.quota ⊤ B i := by
    rw [Station.quota_eq, Station.quota_eq, Station.quota_eq,
      h.reserve_mass,h.weight_mul,mul_mul_mul_comm]
  rw [mul, scale_mul h dis, mul_mul_mul_comm,mul_mul_mul_comm K]
  exact mul_le_mul hs.cost ht.cost (mul_nonneg (by positivity) (quota_pos ..).le)
    ((mul_nonneg (by positivity) (quota_pos ..).le).trans hs.cost)

lemma Coupons.combine [VelocityKit.{0}] (rig : f.Rigorous)
    (ha : b.Ready U A) (hb : b.Ready U B) (hd : b.Ready U D)
    {j} (ca : Coupons f b U A j) (cb : Coupons f b U B j) :
    Coupons f b U D j := by
  have pos {A} (ha : b.Ready U A) (i) : 0 < b.z A i := (ha _ i.1.2).depths.pos i.2
  intro u hu a l c ap al lc cj ν hv
  let d := (l-a)/2
  have dp : 0 < d := half_pos (sub_pos.mpr al)
  have hm : √ν ∈ Set.Ioo 0 1 :=
    ⟨Real.sqrt_pos.mpr hv.1, by simpa using Real.sqrt_lt_sqrt hv.1.le hv.2⟩
  obtain ⟨K,p⟩ := ca.pitches (pos ha) hu hm cj dp
  obtain ⟨L,q⟩ := cb.pitches (pos hb) hu hm cj dp
  refine ⟨K*L, ?_⟩
  filter_upwards [p,q] with i p q
  obtain ⟨s,sf,p⟩ := p
  obtain ⟨t,tf,q⟩ := q
  refine ⟨zipped h s t, funded h dis ha hb sf tf, ?_⟩
  intro e w hw
  have price := sweep lc.le dp.le (p e w hw) (q e w hw)
  have model_eq := model_zip h dis (pos ha) (pos hb) (pos hd) hm.1.le hm.1.le hv.1.le
    (Real.mul_self_sqrt hv.1.le)
  have lp := ap.trans al
  rw [model_eq, model_eq, cant_zip h dis _ _ rig _ _ (lp.trans lc).le le_rfl hw,
    cant_zip h dis _ _ rig _ _ lp.le lc.le hw, ← sub_div,
    ← pack_gap _ _ hw (mul_le_mul_of_nonneg_left lc.le hu.le),
    show l-d-d = a by dsimp [d]; ring] at price
  have eq : c-d-d-a = c-l := by dsimp [d]; ring
  have gain := (tune_gain _ (show a ≤ c-d-d by linarith only [eq, lc])).trans price
  rw [eq, model, Melody.boxPitch, le_div_iff₀ (mul_pos hu (scale_pos ..))] at gain
  exact le_trans (by apply le_of_eq; ring) gain

end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
