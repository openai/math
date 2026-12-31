module
public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Sale.Call
public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Terms

/-! # A grounded sale -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Sale

open FieldSetup Wall Insertion
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p} {h : Hall u l}
  {x : h.Blaze}

open Garland Hall.Blaze Rates Filter _root_.Topology

structure Festival (r : Sale x) (F₀ : S.Metar) (v : PieSeason)
    (c : ℝ) : Prop extends r.Loose F₀ v c where
  ok : S.OkLie
  cue : OnCue l f v.s
  sun : 0 < v.ε
  wide : r.Wide v.B
  gold : r.θ*c ≤ v.u0
  shy : (r.θ*c) / cap v.s ≤ r.H
  issues : ∀ᶠ m in comap Micro.M atTop, Issues l r.chart r.D r.L r.K₀ F₀ v m

variable {r : Sale x} {F₀ : S.Metar} {v : PieSeason} {c : ℝ}

lemma Festival.relay (g : r.Festival F₀ v c) (k : r.a.knot) (d : x.Dock) :
    Relay h.r h.A u.vox u.v r.H (booth d) (micro d) (r.Coin F₀ v c k d) where
  sub := booth_sub d
  fast := big d
  uniform := .of_forall (uniform d)
  handles δ hδ := by
    have fast : Tendsto (micro d) u.U.f (comap Micro.M atTop) :=
      tendsto_comap_iff.mpr (big d)
    have shy : Tendsto (fun i => super (micro d i)) u.U.f (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp
        ((tendsto_rpow_atTop (by norm_num)).comp (big d)))
    have e := (shy.mul_const (r.θ*c + r.H)).eventually
      (ge_mem_nhds (by simpa using hδ))
    filter_upwards [e, fast.eventually g.issues, u.v.wide r.H, g.calls g.wide k d,
      h.valid.glints g.ok g.sun] with i cost issue sitting call bright
    obtain ⟨j,lease⟩ := issue _ _ _ _ call
    rw [u.width,one_mul] at sitting
    exact ⟨r.H,r.θ*c+r.H,by rw [u.width,one_mul], sitting,
      add_nonneg g.cash.le g.ceiling.le, by rw [u.width,mul_one]; exact cost,
      terms g.cue ⟨g.cash,g.gold⟩ g.shy bright lease⟩

variable [Serre.Available.{0}]

lemma Festival.serves (g : r.Festival F₀ v c)
    (voice : h.r.Articulate h.A u.vox u.U) :
    Serves x r.w r.θ c (r.yummy c) r.a r.H r.ε := by
  refine g.toLoose.serves voice (fun k => ?_)
  exact (carry x).pages u.V _ h.cap _ (fun d _ => ⟨_,g.relay k d⟩)
    (.of_forall fun _ _ _ hp => hp)


lemma Pre.serves (hr : r.Pre) (ok : S.OkLie)
    (voice : h.r.Articulate h.A u.vox u.U)
    (cue : ∀ᶠ s in atTop, OnCue l f s)
    (year : ∀ F₀, YearlyPies (Issues l r.chart r.D r.L r.K₀ F₀)) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), r.a.Trial r.w r.P c →
      Serves x r.w r.θ c (r.yummy c) r.a r.H r.ε := by
  obtain ⟨F₀,trend⟩ := hr.trends
  obtain ⟨A,-,issue⟩ := year F₀ 1 le_rfl
  simp only [Real.rpow_one] at issue
  obtain ⟨s,ht,hc,w,ε,pos,u₀,start,issues⟩ :=
    (trend.and (cue.and (hr.wide.and issue))).exists
  have small {b} (hb : 0 < b) : ∀ᶠ c in 𝓝[>] (0:ℝ), r.θ*c ≤ b :=
    mem_nhdsWithin_of_mem_nhds ((continuous_const.mul continuous_id').continuousAt.eventually
      (ge_mem_nhds (by simpa using hb)))
  filter_upwards [ht, small (mul_pos hr.ceiling (show 0 < cap s by positivity)),
    small start] with c tr shy gold trial
  have g : r.Festival F₀ ⟨s,s,A*Real.log s,ε,u₀⟩ c :=
    ⟨⟨⟨hr,trial⟩,w.big,w.room,tr⟩,ok,hc,pos,w,gold,
      (div_le_iff₀ (show 0 < cap s by positivity)).mpr shy,issues⟩
  exact g.serves voice


theorem law [Garland.TransferAPI] (ok : S.OkLie)
    (cue : ∀ᶠ s in atTop, OnCue l f s)
    (voice : ∀ {u : Fixture f} (h : Hall u l), h.r.Articulate h.A u.vox u.U) :
    SellerLaw f l := by
  intro u h x b D meter y wage hp
  obtain ⟨chart,plan⟩ := Garland.TransferAPI.yearly meter x.good
  obtain ⟨L,hL,wages⟩ := ((eventually_ge_atTop (1:ℝ)).and (eventually_all.mpr fun k =>
    ((tendsto_inv_atTop_zero.eventually (ge_mem_nhds (wage k).1)).and
      (eventually_ge_atTop (y k))))).exists
  obtain ⟨K₀,hK,year⟩ := plan L hL
  refine ⟨chart.toRanking, ?_⟩
  intro I _ _ _ π hs Z w hw θ hθ η hη
  obtain ⟨E,P,big,g,strong⟩ := Baste.strong hw hs hp (one_pos.trans_le hK) hη
  refine ⟨P,big,g,?_⟩
  intro m hm a ha H hH ε he
  let r : Sale x := ⟨b,D,y,chart,L,K₀,I,π,Z,w,θ,η,E,P,g,m,a,H,ε⟩
  have hr : r.Pre := ⟨wage,wages,hθ,strong,ha,hm,hH,he⟩
  exact hr.serves ok (voice h) cue year

end OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Sale
