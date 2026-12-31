module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Studio.Grill.Cook
public import OAI.NumberTheory.Langlands.LatticeModifications.Request
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Economy

/-!
# Annual heat

The mask and age are chosen independently of badge prices and areas.
Epsilon and width neighborhoods may be chosen before Coupons are
issued. Packing Era data are allowed to depend on the prices (even
perturbed) and the words.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

open Filter _root_.Topology Set PIT Custodian Supply Wall Pillar

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {s : Spire l}
  {u : EaglePath s} {Ω : Mask S}
  {K : LabelKit} {R : RateAtlas K}
  {I : Type} {M : Machine I} {lm : Lamps M} {h : Holders lm} {b : Books h.gears}
  {H : Fleet R p} {t : Terrain l y}

namespace Studio
variable [Vent]
  {σ : Summit u Ω} {k : Crown u.D}
  {P : Parade H t b} {r : PIT.Station I} {D : Deck r.U}
  {paint : Paint S r} {z : Booklet h b s.Pair}
  (st : Studio σ k P r D paint z)

variable [Roofs] [VentLaw] [Campaign.HaveLandings] [Campaign.RecitalLaw.{0,0,0}]

section
variable (dim : 0 < S.clock.totalDim)
    {D' : ℕ → ℝ → ℝ} (act : ∀ x : Bus H l, Ride.Act.{0} x D')

include st dim act

lemma heat_year {m n j k' f g d e G a μ w t'}
    (pw : 0 < w) (pt : 1 ≤ t') (pg : σ.WeakGrade m G)
    (pm : 0 ≤ μ) (cost : σ.Budget m G (σ.one m) a μ)
    (sx : σ.Strip m n j w d f) (sy : σ.Strip m n k' w e g)
    (sz : σ.Strip m n (j+k') w (d+e) (f+g)) :
    let q := u.air.shape.duo.dim
    let c := (σ.eagle k).coupon n a
    ∀ᶠ i in r.U.f, ∀ A B C, ok r D i A → ok r D i B → ok r D i C →
      CatWords A B C → lags (D.tray i) B A →
      σ.Covers m G (paint (r.here A.width,j)) d t' →
      σ.Covers m G (paint (r.here B.width,k')) e 1 →
      (reg D z i A).Griddle (reg D z i B) (reg D z i C)
        (holders h) (b.mul A B C) q (D' q)
        (c j f) (c j (addC f w)) (c k' g) (c k' (addC g w))
        (c (j+k') (addC (f+g) w)) w t' μ := by
  intro q c
  filter_upwards [st.issued sx a,st.issued sy a,st.issued sz a] with i X Y Z
  intro A B C hA hB hC cat lag x y
  have z' : σ.Covers m G (paint (r.here C.width,j+k')) (d+e) (t'+1) := by
    have width : C.width = A.width + B.width :=
      cat.eq ▸ funext fun _ => Finset.sum_union cat.disj
    rw [width,map_add]
    exact map_add paint (r.here A.width,j) (r.here B.width,k') ▸ x.stacked y
  let L : st.Grill i :=
    ⟨A,(X A hA).1,m,G,a,n,w,μ,pg,sx.1.late,pw,pm,cost⟩
  have h := zero_lt_one.trans_le pt
  have pd : 0 < u.air.shape.duo.dim := by rw [Summit.work_dim]; exact Nat.mul_pos (by decide) dim
  exact L.griddle (act _) pd cat lag pt (L.pairing sx (X A hA) h x)
    (L.pairing sy (Y B hB) one_pos y)
    (L.pairing sz (Z C hC) (add_pos h one_pos) z')
    (σ.ticket_add ..).symm

end

omit [GenericKit] [VelocityKit] [Serre.Available] [Vent] [Roofs]
  [VentLaw] [Campaign.HaveLandings] [Campaign.RecitalLaw] in
private lemma together {p q r : ℕ × ℝ → Prop} {j k : ℝ}
    (hp : ∀ᶠ a in atTop ×ˢ 𝓝 j, p a)
    (hq : ∀ᶠ a in atTop ×ˢ 𝓝 k, q a)
    (hr : ∀ᶠ a in atTop ×ˢ 𝓝 (j+k), r a) :
    ∃ J ∈ 𝓝 j, ∃ K ∈ 𝓝 k, ∀ᶠ n in atTop, ∀ x ∈ J, ∀ y ∈ K, p (n,x) ∧ q (n,y) ∧ r (n,x+y) := by
  let F := (atTop : Filter ℕ) ×ˢ (𝓝 j ×ˢ 𝓝 k)
  have x : Tendsto (fun a => a.2.1) F (𝓝 j) := tendsto_fst.comp tendsto_snd
  have y : Tendsto (fun a => a.2.2) F (𝓝 k) := tendsto_snd.comp tendsto_snd
  have n : Tendsto Prod.fst F atTop := tendsto_fst
  obtain ⟨N,hN,t,ht,w⟩ := eventually_prod_iff.mp (((n.prodMk x).eventually hp).and
    (((n.prodMk y).eventually hq).and ((n.prodMk (x.add y)).eventually hr)))
  obtain ⟨J,hJ,K,hK,h⟩ := eventually_prod_iff.mp ht
  exact ⟨_,hJ,_,hK,hN.mono fun _ hn _ hx _ hy => w hn (h hx hy)⟩

include st

lemma heat [ActKit.{0}] (dim : 0 < S.clock.totalDim)
    {T} (box : H.BoxLaw.{0} T)
    {U : UFrame (ℕ × Mask S)} (age : Tendsto Prod.fst U.f atTop)
    (pos : ∀ᶠ a in U.f, 0 < mass Ω a.2) :
    Heat r D (σ.eagle k) paint z U := by
  obtain ⟨D',dimmer,act⟩ := ActKit.issue T
  rintro x y j k' _ _ pj pk f g hf hg ⟨p,pp,cushion⟩ w pw
  refine ⟨u.air.shape.duo.dim,_,p,dimmer u.air.shape.duo.dim,?_⟩
  intro ε pe
  obtain ⟨m,G,d,e,pg,drep,erep,vx,vy,cost⟩ :=
    st.deals.heat hg.weak pp cushion.self_of_nhds.2 ε pe
  obtain ⟨J,hJ,L,hL,strip⟩ := together (st.strips drep pj hf.mem w)
    (st.strips erep pk hg.mem w)
    (st.strips (drep.stacked erep) (add_pos pj pk) (σ.O.costs.add_mem hf.mem hg.mem) w)
  have ct := paint.continuous_of_finiteDimensional
  obtain ⟨X,hX,J',hJ',payX⟩ := mem_nhds_prod_iff.mp ((ct.tendsto _).eventually vx)
  obtain ⟨Y,hY,L',hL',payY⟩ := mem_nhds_prod_iff.mp ((ct.tendsto _).eventually vy)
  refine ⟨X,hX,Y,hY,_,inter_mem hJ hJ',_,inter_mem hL hL',?_⟩
  filter_upwards [age.eventually strip,pos] with a make pa j' hj l' hl
  obtain ⟨sx,sy,sz⟩ := make _ hj.1 _ hl.1
  have h := st.turn.valid.usable.sound.gross_nonneg hg.wide
  intro c
  filter_upwards [st.heat_year dim (act box) pw pp pg
    (mul_nonneg (add_nonneg h pe.le) pa.le) (cost a.2) sx sy sz]
    with i yr A B C hA hB hC cat lag ax by'
  exact ⟨p,_,zero_le_one.trans pp,le_rfl,le_rfl,
    yr A B C hA hB hC cat lag
      (payX (a := (_, _)) ⟨ax,hj.2⟩)
      (payY (a := (_, _)) ⟨by',hl.2⟩)⟩

end Studio
end OAI.NumberTheory.Langlands.LatticeModifications.Worth
