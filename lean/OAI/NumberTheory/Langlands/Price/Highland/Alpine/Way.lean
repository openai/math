module

public import OAI.NumberTheory.Langlands.Price.Highland.Alpine.Pass

/-!
# Passage of edge bounds through evaluations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price.Highland.Alpine
open Complex (I)
open Filter Topology Set
open DG CategoryTheory

variable {C : DGCat.{0}} [Stable C] {ι : Type} {U : UFrame ι}
  {K : BUP U (fun _ => C)} {p : Zoom K}

variable {N : ι → TriCat.{0}} {Q : ∀ i, Price (N i)} {L : ∀ i, C.Obj ⥤ N i}
  {E M : TriCat.{0}} {H : Price E} {G : E ⥤ K.cat.Obj} {R : Price M} {F : E ⥤ M}

/-- Component bounds with asymmetric edge losses. -/
structure Way (p : Zoom K) (Q : ∀ i, Price (N i)) (L : ∀ i, C.Obj ⥤ N i)
    (k s : ℝ) : Prop where
  nn : 0 ≤ k
  exact : ∀ᶠ i in U.f, @TriCat.Exact C.triCat (N i) (L i)
  coarse : ∀ᶠ i in U.f, (p.comp I i).Sends (Q i) (L i) (2*p.D)
  cost : ∀ᶠ i in U.f, ∀ Z, (Q i).mass ((L i).obj Z) ≤ k * (p.comp I i).mass Z
  hi ε : 0 < ε → ∃ v ∈ uhp, ∀ᶠ i in U.f,
    ∀ ⦃r Z⦄, (p.comp v i).Ge r Z → (Q i).Ge (r-ε) ((L i).obj Z)
  lo ε : 0 < ε → ∃ v ∈ uhp, ∀ᶠ i in U.f,
    ∀ ⦃r Z⦄, (p.comp v i).Low r Z → (Q i).Low (r+(s+ε)) ((L i).obj Z)

namespace Way

variable {k s : ℝ} (w : Way p Q L k s) (h : Alpine p)
include w h
private lemma wide {v} (a : v ∈ uhp) :
    ∃ c, ∀ᶠ i in U.f, ∀ Z, (Q i).mass ((L i).obj Z) ≤ c * (p.comp v i).mass Z := by
  obtain ⟨c,t⟩ := h.turn a i0
  refine ⟨k * Real.exp c, ?_⟩
  filter_upwards [w.cost,t] with i b d Z
  rw [mul_assoc]
  exact (b Z).trans (mul_le_mul_of_nonneg_left (d.mass Z) w.nn)

variable (src : p.Source H G) (dst : Zoom.Evaluator G Q L R F) {X : E}
include dst

private lemma endStamp {x : K.pre.Obj} (e : K.ob x ≅ G.obj X) :
    (DSeries.now U N Q).Stamp R (fun i => (L i).obj (x.1 i)) (F.obj X) where
  bulk := by
    obtain ⟨⟨a,b,f⟩,c,m⟩ := h.base.bulk.mp x.2
    refine ⟨⟨a-2*p.D-1,b+2*p.D,?_⟩, ⟨k*c,?_⟩⟩
    · filter_upwards [w.coarse,f] with i t r
      exact ⟨t.ge ((p.comp I i).high_ge r.1) (by linarith),t.low r.2⟩
    · filter_upwards [w.cost,m] with i t r
      exact (t _).trans (mul_le_mul_of_nonneg_left r w.nn)
  tendsto_mass := dst.mass X x e
  tendsto_Z := dst.charge X x e
  tendsto_r r := dst.r r X x e

variable [BUP.Law] [U.CI]
include src

lemma ge {r} (g : H.Ge r X) : R.Ge r (F.obj X) := by
  obtain ⟨_,⟨e⟩⟩ := h.rep (G.obj X)
  intro q l
  obtain ⟨v,a,t⟩ := w.hi ((r-q)/2) (by linarith)
  exact DSeries.Stamp.transport_ge (C := fun _ => C.triCat)
    (h.stamp a e) (w.endStamp h dst e) w.exact (w.wide h a).choose_spec t
    (p := r) (fun _ z => (h.display src v a).high (g z)) (by linarith)

lemma low {r} (g : H.Low r X) : R.Low (r+s) (F.obj X) := by
  obtain ⟨_,⟨e⟩⟩ := h.rep (G.obj X)
  refine R.low_of_forall fun q l => ?_
  obtain ⟨v,a,t⟩ := w.lo (q-(r+s)) (by linarith)
  have z := DSeries.Stamp.transport_low (C := fun _ => C.triCat)
    (h.stamp a e) (w.endStamp h dst e) w.exact (w.wide h a).choose_spec t
    ((h.display src v a).low g)
  rwa [show r+(s+(q-(r+s)))=q by ring] at z

lemma mass (X) : R.mass (F.obj X) ≤ k * H.mass X := by
  obtain ⟨_,⟨e⟩⟩ := h.rep (G.obj X)
  rw [← src.base.mass]
  exact DSeries.Stamp.transport_mass (C := fun _ => C.triCat)
    (h.stamp i0 e) (w.endStamp h dst e) w.cost

end Way

variable (h : Alpine p)
include h

lemma tinyWay (r : ∀ᶠ i in U.f, ReadsBoundary p.P (p.δ i) (Q i) (L i)) :
    Way p (p.tinyScale Q) L (Real.exp p.D) 0 where
  nn := (Real.exp_pos _).le
  exact := r.mono fun _ z => z.exact
  coarse := by
    filter_upwards [r,pos h] with i z a
    have c := coarse_sends h.drop z a i0
    constructor
    · intro _ _ g
      rw [Zoom.tinyScale,scale_ge,sub_zero]
      exact c.ge g
    · intro _ _ g
      rw [Zoom.tinyScale,scale_low,sub_zero]
      exact c.low g
  cost := (r.and (pos h)).mono fun _ z => tiny_cost h.drop z.1 z.2
  hi ε e := by
    obtain ⟨v,a,x,s⟩ := left_edge p.D p.d (show (-1:ℝ)/2 < 0 by norm_num) e
    refine ⟨v,a,?_⟩
    filter_upwards [r,pos h] with i z b q X g
    rw [Zoom.tinyScale,scale_ge,sub_zero]
    exact from_left h.drop z b le_rfl a x s g
  lo ε e := by
    obtain ⟨v,a,x,s⟩ := left_edge p.D p.d (show (-2:ℝ) < 0 by norm_num) e
    refine ⟨v,a,?_⟩
    filter_upwards [r,pos h] with i z b q X g
    rw [Zoom.tinyScale,scale_low,sub_zero,zero_add]
    exact past h.drop z b a x s g

lemma fixedWay {a r} (b : 0 < a) (ar : a/p.Y ≤ r)
    (w : ∀ᶠ i in U.f, ReadsBoundary p.P a (Q i) (L i)) :
    Way p Q L (a^p.d * coarseCost p.D p.A r) (skid p.D p.A * (a/p.Y)^slope p.D) where
  nn := mul_nonneg (pow_pos b _).le coarse_pos.le
  exact := w.mono fun _ z => z.exact
  coarse := (w.and (pos h)).mono fun _ z => coarse_sends h.drop z.1 z.2 i0
  cost := by
    filter_upwards [w,pos h,small h b] with i z c d
    exact fixed_cost h.drop z c d ar
  hi ε e := by
    obtain ⟨v,hv,x,s⟩ := left_edge p.D p.d (show (-1:ℝ)/2 < 0 by norm_num) e
    refine ⟨v,hv,?_⟩
    filter_upwards [w,pos h,small h b] with i z c d q X
    exact from_left h.drop z c d hv x s
  lo ε e := by
    obtain ⟨v,hv,x,s⟩ := right_edge p.D p.d e
    refine ⟨v,hv,?_⟩
    filter_upwards [w,pos h,small h b] with i z c d q X
    exact from_right h.drop z c d hv x s

end OAI.NumberTheory.Langlands.Price.Highland.Alpine
