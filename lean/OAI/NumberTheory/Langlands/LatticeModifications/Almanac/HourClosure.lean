module

public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Hour
import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Bridge

/-!
# Closing the hour argument

A rail comparison always admits a *largest* remote swatch below
any actual cut. Thus bridge inequalities for eligible receipts,
together with the kiosk criterion in the CM-accessible case,
give mutual inequalities on these largest swatches for gifts.

-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Almanac

open Anchor Filter _root_.Topology

open scoped RankMetric in
private lemma largest {L M : Type*} [Lattice L] [OrderBot L] [Ranked L]
    [MetricSpace L] [RankMetric L] [CompleteSpace L]
    [Lattice M] [OrderBot M] [Ranked M] [MetricSpace M] [RankMetric M]
    {f : L → M} {c} (r : Rail f c) {G : Set L}
    (closed : IsClosed G) (bot : ⊥ ∈ G) (sup : ∀ x ∈ G, ∀ y ∈ G, x ⊔ y ∈ G)
    (a : M) : ∃ k ∈ G, f k ≤ a ∧ ∀ x ∈ G, f x ≤ a → x ≤ k := by
  let p : {x // x ∈ G ∧ f x ≤ a} → L := Subtype.val
  have h (s) : f (Finset.sup s p) ≤ a := by
    rw [r.finset_sup]
    exact Finset.sup_le fun x _ => x.2.2
  have t : Stores p (rk a / c) := fun s => by
    rw [le_div_iff₀ r.pos, ← r.rank]
    exact rk_mono (h s)
  exact ⟨store p, t.closed closed bot sup fun x => x.2.1,
    le_of_tendsto' ((r.continuous.tendsto _).comp t.tends) h,
    fun x hx h => t.upper ⟨x,hx,h⟩⟩

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {I : Type}
variable {X : I → WireSys B.N} {s : I → Shipment}
variable {o' : Outpost B} {l' : S.Scope o'.p} {a' : S.QuakeShape} {b' : Banner l' a'}
variable {D : Diary o b X s} {E : Diary o' b' X s}
  {U : UFrame I} {d : D.Plaint} {d' : E.Plaint}
variable {g : I → ℝ} {c c' μ ν : ℝ} {Ω : Plaque S} [U.CI]

private lemma coupon_match (h : Hour D E U d d')
    (p : D.Good U g c μ) (q : E.Good U g c' ν)
    (d₁ : d.Good (D.during U) Ω) (d₂ : d'.Good (E.during U) Ω) :
    ∃ x ∈ (meter S X s U g).In (swatch S X s),
      D.P.coupon (D.during U) d ≤ D.cash U g x ∧ E.cash U g x ≤ E.gift U Ω := by
  obtain ⟨x,z,z',sw,t,t',hz,hz'⟩ :=
    h.bridge p.calib.works q.calib.works d₁.toValid d₂.toValid
  have y := p.redeemed.invests.tracks d₁
  have y' := q.redeemed.invests.tracks d₂
  have paid := (q.calib.paid_iff t').mp (y'.1.of_gap (hz'.eventually (ge_mem_nhds zero_lt_one)))
  have k := paid.tracks
  exact ⟨_,⟨x,k,sw⟩, (y.le_iff (p.calib.tracks t k)).mpr hz,
    (((q.calib.tracks t' k).le_iff y').mpr hz').trans (q.redeemed.invests.upper d₂)⟩

omit [GenericKit] [VelocityKit] [Serre.Available] in
private lemma bigger {j} {q : Fare} (h : q.Fits j) :
    ∃ r : Fare, r.Fits j ∧ q.1 < r.1 ∧ q.2 < r.2 := by
  obtain ⟨x,y,z⟩ := h
  let t := (j - q.1 - q.2) / 3
  refine ⟨(q.1 + t, q.2 + t),⟨?_,?_,?_⟩,?_,?_⟩ <;> dsimp [t] <;> linarith

private lemma sandwich {n : Cradle l a} {n' : Cradle l' a'}
    (cp : Calibrated D.r U (word s) g c) (cq : Calibrated E.r U (word s) g c')
    (p : D.P.Crown (D.during U) n μ) (q : E.P.Crown (E.during U) n' ν)
    (bright : n.Bright b (D.during U) D.towns) (j : b.j = b'.j)
    (h : Overlaps D E U n) (Ω : Plaque S) :
    ∃ x ∈ (meter S X s U g).In (swatch S X s),
      D.gift U Ω ≤ D.cash U g x ∧ E.cash U g x ≤ E.gift U Ω := by
  have sound : ∀ᶠ i in U.f, (s i).Sound := (E.r.down U).eventually_iff.mp q.sound
  obtain ⟨x,hx,lo,max⟩ := largest cq.rail
    ((meter S X s U g).closed_in (swatch S X s))
    ⟨⊥, Tariff.tracks_bot _, sound.mono fun _ e => Shipment.swatch_bot S _ e⟩ (by
      rintro _ ⟨u,t,hu⟩ _ ⟨v,t',hv⟩
      refine ⟨_,t.sup t',?_⟩
      filter_upwards [sound,hu,hv] with i e a b using Shipment.Swatch.sup S _ e a b) (E.gift U Ω)
  refine ⟨x,hx,p.sheds bright Ω _ ?_,lo⟩
  intro Ω' sub B near H pos d u m
  obtain ⟨c,c',d',reach,near',all⟩ := h B near H pos d
  obtain ⟨f',r',i',e',x',y',-⟩ :=
    q.footprint d' Ω' m Set.univ Set.univ (by simp) (by simp)
  obtain ⟨f,r,i,e,x₁,y,room⟩ := p.footprint d Ω' m (interior _) (interior _)
    (by rw [interior_interior]; exact x') (by rw [interior_interior]; exact y')
  refine ⟨c,reach,f,r,i,e,x₁,y, fun a ha => ?_⟩
  obtain ⟨b₁,hb,l₁,l₂⟩ := bigger (ha.mono j.le)
  have ga : (⟨f,a,c⟩ : D.Plaint).Good (D.during U) Ω' :=
    ⟨⟨r,ha,reach.nears pos near⟩,i⟩
  have gb : (⟨f',b₁,c'⟩ : E.Plaint).Good (E.during U) Ω' :=
    ⟨⟨r',hb,near'⟩,i'⟩
  have wt := all f f' r r' e e' room a b₁ ha hb l₁ l₂
  obtain ⟨z,hz,g,g'⟩ := coupon_match wt ⟨cp,p.redeemed⟩ ⟨cq,q.redeemed⟩
    (ga.mono sub) (gb.mono sub)
  exact g.trans (cp.rail.mono (max z hz g'))

theorem hourLaw (S : FieldSetup F) (B : Backdrop) : HourLaw S B := by
  intro o o' l l' a a' b b' n n' I U _ X s D E g c c' μ ν cp cq p q bp bq j h h'
  rw [Share.iff_cash ⟨cp,p.redeemed⟩ ⟨cq,q.redeemed⟩]
  intro Ω
  obtain ⟨x,hx,f,g⟩ := sandwich cp cq p q bp j h Ω
  obtain ⟨y,-,f',g'⟩ := sandwich cq cp q p bq j.symm h' Ω
  obtain rfl := le_antisymm (cq.rail.le_iff.mp (g.trans f')) (cp.rail.le_iff.mp (g'.trans f))
  exact ⟨x,hx,g'.antisymm f,g.antisymm f'⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Almanac
