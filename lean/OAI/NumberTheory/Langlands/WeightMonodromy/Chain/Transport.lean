module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceTransport
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.FiniteAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Basic
import OAI.NumberTheory.Langlands.CAT0Projection
import OAI.NumberTheory.Langlands.CapMetric

/-!
# Transporting an interpolation

Paper 7 K2–K3. Black box for expanding and retracting the board
during interpolation. Lift two fresh endpoints to the large board.
On the first emission constraint, the lifted point remains a minimizer,
so initial excess cost controls squared distance to this lift as well as
excess longitude. Now interpolate with the second endpoint lift, then
retract. Lift and retraction are nonexpansive and exactly round-trip on
the fresh endpoints, hence also recover their interpolating chord.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open MT EN

variable {B : Bank} {b c : Board} {R : ℝ} {t δ : ℝ}

section
variable {G : Geo finiteKit} {X : L} {A : AL} {x y : State G X} {p q r : Em G A}
  {f : X → A}

lemma sees_interp (hp : Sees p x f) (hq : Sees q y f)
    (hr : r.state = interp p.state q.state t) :
    Sees r (interp x y t) f := by
  rw [Sees,hr]
  exact hp.emit.interp hq.emit t

lemma miss_interp (hp : miss p x f ≤ δ) (hq : miss q y f ≤ δ)
    (hr : r.state = interp p.state q.state t) (ht : t ∈ Set.Icc 0 1) :
    miss r (interp x y t) f ≤ δ := by
  rw [miss,hr]
  refine (disp_interp_le _ _ _ _ _ _ ht.1 ht.2).trans ?_
  exact (add_le_add
    (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hq ht.1)).trans_eq (by ring)
end

lemma ready_interp {X : L} {x y : State B.geo X} {draw : X → Ω}
    (hx : Ready B b R x draw) (hy : Ready B b R y draw) (t) :
    Ready B b R (interp x y t) draw where
  nonneg := hx.nonneg
  low A f := (hx.low A f).interp (hy.low A f) t
  actual a ha := sees_interp (hx.actual a ha) (hy.actual a ha) (interp_self ..).symm

private lemma regret {G : Geo finiteKit} {X : L} {x y : State G X}
    {s : Set (State G X)} (hs : GeoConvex s)
    (hx : x ∈ s) (hy : y ∈ s)
    (hm : ∀ z ∈ s, ∀ d, 0 ≤ d → cost d y ≤ cost d z)
    (hd : 0 ≤ δ) :
    bill δ x y ≤ cost δ x - cost δ y := by
  have proj : IsGeoProj s 0 y := by
    refine isGeoProj_of_min hs hy (fun z hz => ?_)
    rw [dist_comm _ y, dist_comm _ z]
    apply le_of_sq_le_sq _ dist_nonneg
    by_contra! h
    have hn := sub_pos.mpr h
    obtain ⟨d,hd⟩ := exists_gt (max 0 ((lon z - lon y)/(dist y 0 ^ 2 - dist z 0 ^ 2)))
    rw [max_lt_iff, div_lt_iff₀ hn] at hd
    have hcost := hm z hz d hd.1.le
    rw [cost,cost] at hcost
    linarith [hd.2]
  have h := proj.obtuse x hx
  rw [dist_comm y x, dist_comm _ y, dist_comm 0 x] at h
  unfold bill cost
  linear_combination δ * h

private lemma segment_dist {G : Geo finiteKit} {X Y : L} (g : State G X → State G Y)
    (hg : ∀ x y, dist (g x) (g y) ≤ dist x y)
    {x p q} (hd : dist p q ≤ dist (g p) (g q))
    (ht : t ∈ Set.Icc 0 1) :
    dist (g (interp x q t)) (interp (g p) (g q) t) ≤ dist x p := by
  have he : g (interp p q t) = interp (g p) (g q) t := by
    refine eq_interp ht.1 ht.2 ((hg _ _).trans ?_) ((hg _ _).trans ?_)
    · rw [dist_interp_left _ _ ht.1 ht.2]
      exact mul_le_mul_of_nonneg_left hd ht.1
    · rw [dist_interp_right _ _ ht.1 ht.2]
      exact mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr ht.2)
  rw [← he]
  refine (hg _ _).trans ((dist_interp_interp_le _ _ _ _ ht.1 ht.2).trans ?_)
  rw [dist_self,mul_zero,add_zero]
  exact mul_le_of_le_one_left dist_nonneg (sub_le_self _ ht.1)

theorem transport_segment [TransportAPI B] [FiniteAPI B.geo]
    (T : Tape b.slots) (U : Tape c.slots) (hbc : b ≤ c)
    (δ : ℝ) (hd : 0 ≤ δ) {f : Ω → T.A}
    (hf : ReadsOnly b.slots f) (he : f ∘ T.draw = id)
    {p q : Em B.geo T.A}
    (hp : Ready B b R p.state T.draw)
    (hq : Ready B b R q.state T.draw)
    (hp0 : Em.c B.geo _ 0 ≤ p)
    (hq0 : Em.c B.geo _ 0 ≤ q)
    {x : U.Space B} (hx : Ready B c R x U.draw)
    (h : Sees p x (f ∘ U.draw))
    (ht : t ∈ Set.Icc 0 1) :
    ∃ (z : U.Space B) (y : T.Space B),
      Ready B c R z U.draw ∧
      Sees q z (f ∘ U.draw) ∧
      Cedes b.slots (interp x z t) U.draw y T.draw ∧
      bill δ y (interp p.state q.state t) ≤
        (cost δ x - base B c R δ) - (cap δ p - base B b R δ) := by
  obtain ⟨l,dl,cl,rl⟩ := TransportAPI.lift (B := B) T U hbc (le_refl R)
  obtain ⟨g,dg,cg,rg⟩ := TransportAPI.retract (B := B) T U hbc R
  simp only [bill_zero] at rl rg
  let s (a : Em B.geo T.A) :=
    {z : U.Space B | Ready B c R z U.draw ∧ Sees a z (f ∘ U.draw)}
  have cs : GeoConvex (s p) :=
    fun _ hm _ hn _ _ _ => ⟨ready_interp hm.1 hn.1 _,
      sees_interp hm.2 hn.2 (interp_self ..).symm⟩
  have sl (a : Em B.geo T.A) (ha : Ready B b R a.state T.draw) :
      l a.state ∈ s a :=
    ⟨(rl _ ha).1,(cl _).sees hf (by rw [he]; exact Sees.self a)⟩
  have bound (a : Em B.geo T.A) (ha0 : Em.c B.geo _ 0 ≤ a) {z} (hz : z ∈ s a)
      (d) (hd' : 0 ≤ d) :
      cap d a + d * dist (g z) a.state ^ 2 - base B b R d ≤ cost d z - base B c R d := by
    have ha := (cg z).sees hf hz.2
    rw [he] at ha
    exact (sub_le_sub_right (FiniteAPI.fresh ha ha0 hd') _).trans ((rg z hz.1).2 d hd')
  have lo (z) (hz : z ∈ s p) (d) (hd' : 0 ≤ d) :
      cap d p - base B b R d ≤ cost d z - base B c R d :=
    (sub_le_sub_right (le_add_of_nonneg_right (mul_nonneg hd' (sq_nonneg _))) _).trans
      (bound p hp0 hz d hd')
  have mincost (z) (hz : z ∈ s p) (d) (hd' : 0 ≤ d) :=
    (sub_le_sub_iff_right _).mp (((rl _ hp).2 d hd').trans (lo z hz d hd'))
  have roundtrip (a : Em B.geo T.A) (ha : Ready B b R a.state T.draw)
      (ha0 : Em.c B.geo _ 0 ≤ a) : g (l a.state) = a.state := by
    have hrt := (bound a ha0 (sl a ha) 1 zero_le_one).trans ((rl _ ha).2 1 zero_le_one)
    rw [one_mul,cap,sub_le_sub_iff_right,add_le_iff_nonpos_right] at hrt
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hrt (sq_nonneg _)))
  refine ⟨_,_, (sl q hq).1,(sl q hq).2,cg _, ?_⟩
  suffices hv : bill δ (g (interp x (l q.state) t)) (interp p.state q.state t) ≤
      bill δ x (l p.state) by
    refine (hv.trans (regret cs ⟨hx,h⟩ (sl p hp) mincost hd)).trans ?_
    linear_combination lo _ (sl p hp) δ hd
  unfold bill
  apply add_le_add
  · have h1 := (rg _ (ready_interp hx (sl q hq).1 t)).2 0 le_rfl
    have h2 := (rl _ hp).2 0 le_rfl
    have h3 := (rl _ hq).2 0 le_rfl
    have h4 := mincost x ⟨hx,h⟩ 0 le_rfl
    rw [lon_interp _ _ ht.1 ht.2]
    simp only [cost,zero_mul,add_zero] at h1 h2 h3 h4
    rw [lon_interp _ _ ht.1 ht.2] at h1
    have t0 := ht.1
    have t1 := sub_nonneg.mpr ht.2
    linear_combination h1 + (1-t) * h2 + t * h3 + t * h4
  · refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ?_ _) hd
    have d := dl p.state q.state
    have dm := segment_dist g dg (x := x) (p := l p.state) (q := l q.state) (t := t)
    rw [roundtrip p hp hp0, roundtrip q hq hq0] at dm
    exact dm d ht

end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
