module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Lagoon.Lake
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Primed
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Production

/-!
# The sibling deck vacuum
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

namespace Lagoon
open Supply Vacuum Finset Filter Dust
open scoped Topology


lemma pad (V : Album) (F : Face) (H : ℝ) {ε : ℝ} (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ θ, ∀ s ∈ F.slots, ∀ y z, 0 ≤ y → (∀ c, y c ≤ H) →
      0 ≤ z → (∀ c, z c ≤ δ) → |V.vol θ s (y+z) - V.vol θ s y| ≤ ε := by
  have h (s) : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ θ, ∀ y z, 0 ≤ y → (∀ c, y c ≤ H) →
      0 ≤ z → (∀ c, z c ≤ δ) → |V.vol θ s (y+z) - V.vol θ s y| ≤ ε := by
    obtain ⟨ξ,n,k⟩ := width_modulus isCompact_univ (V.continuous s) H e
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds n)]
      with δ g θ y z a b c d
    exact k _ trivial _ _ a b c (fun i => (d i).trans (le_of_lt g))
  refine Eventually.exists (f := 𝓝[>] (0:ℝ)) ?_
  filter_upwards [(eventually_all_finset F.slots).mpr (fun s _ => h s),
    self_mem_nhdsWithin] with δ k n
  exact ⟨n,fun θ s m => k s m θ⟩

variable {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
    {F : Face} {v : (Col → ℝ) → ℝ} {V : Album} {S : Scheme}
variable [Couple] [ColKit] [RotorKit.{0,0}]

lemma roll (ne : F.Nonempty) {T : Tray} {θ : V.Θ} {d : Draft} {p : Delta}
    (vol : ∀ x, 0 ≤ x → F.supports x → V.total F x = v x)
    (j : Job) (q : Budget) (g : q.gap F.slots.card ≤ j.e)
    {n} (card : T.card ≤ n)
    (t : (dialSettings j q n).Tuned T F (V.vol θ))
    (f : Forecast V F T j.L θ q)
    (slack : (T.kit.tokens.slack : ℝ) ≤ 1)
    (z : Lake U N S d p T F q)
    (R : p.R = j.L) (old : p.old = j.t) (y : z.σ = V.vol θ) :
    ∀ᶠ i in U.f,
      Checks T.kit F (z.r i).scale (S.book d (z.w i)) (z.c i)
        v j.R (5*j.e) j.d j.η j.count := by
  have o : Oracle U (T.shelf F) j.t z.r z.c z.w₀ (V.vol θ) := by
    rw [←old,←y]; exact z.old
  let r : Road U N (dialSettings j q n) T F :=
    ⟨_,t,z.c,z.r,z.w₀,z.bundle.mono (fun _ k => k.stock₀),o⟩

  have l : (3*T.card+1)*(dialSettings j q n).δ ≤ q.e/3 := by
    change _ * ((q.e/3)/(3*n+1)) ≤ _
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm _ (q.e/3)]
    exact mul_le_mul_of_nonneg_left
      (by linarith [show (T.card : ℝ) ≤ n by exact_mod_cast card])
      (by have := q.positive; positivity)
  have lift := z.sonde (V.vol V.center) (fun b => by rw [y]; exact f (R ▸ b))
  rw [R] at lift
  filter_upwards [r.sonde (V.vol V.center) q l (fun b => f b),z.bundle,lift,
    swivel j o.joint,r.sorted,
    grip r.names r.prices ne (show 0 < 5*j.e from mul_pos (by norm_num) j.epos)]
    with i so a lift sw sorted gp
  let h : Factory T F (z.r i) (z.w₀ i) (z.c i) j :=
    ⟨⟨j.L,_,q,r.names,add_le_add le_rfl slack,so⟩,a.stock₀,sw,g,slack,ne,sorted⟩
  let a' : Room T F (z.r i) (z.b i) (z.c i) j.R' :=
    ⟨j.L,_,q,r.names,add_le_add le_rfl slack,lift so⟩
  exact checks h a' (a.paper z.spring.legible) g gp vol

variable [ResponseLaw]
variable {D : Deck U} {t : Tempo U} {r : I → RateCard} {c : ∀ i, Cost (N i)}
    {w w₀ : ∀ i, Weave (N i) Badge}

lemma siblingYear (h : S.Primed D t F r c w v)
    (bundle : ∀ᶠ i in U.f, BundleWeave S (D.tray i) (c i) (w i) (w₀ i))
    (vol : ∀ x, 0 ≤ x → F.supports x → V.total F x = v x)
    {θ : I → V.Θ} (k : Tendsto θ U.f (𝓝 V.center)) (j : Job) (τ : Tune)
    (o : ∀ᶠ i in U.f,
      Oracle (D.epoch.inn i) ((D.tray i).shelf F) j.t r c w₀ (V.vol (θ i)) ∧
      Soot.Yield (D.epoch.inn i) ((D.tray i).shelf F) τ r c w S.arity (V.vol (θ i))) :
    ∀ᶠ i in U.f,
      Checks (D.kit i) F (r i).scale (S.book (t.design.seq i) (w i)) (c i)
        v j.R (5*j.e) j.d j.η j.count := by
  obtain ⟨m,b⟩ := ceiling V F j.L
  obtain ⟨q,rfl,u,-,g⟩ := plan j F b.1
  have vd := h.choir.valid
  obtain ⟨a,m,u'⟩ := h.unlit
  have sub : D.Covers F := fun _ m => by rw [h.choir.shape _ m]; exact h.sub
  have frozen : D.epoch.Frozen t.design.seq := h.choir.tempo a m ▸ vd.design_frozen m

  let H := 1 + S.shape.card * j.L
  have hp : 0 < H := by unfold H; have := j.Lpos; positivity
  let ε := (q.e/3)/(fanCost j.t.size+1)
  have ep : 0 < ε := by unfold ε; have := q.positive; positivity
  have eq : ε ≤ q.e/3 :=
    div_le_self (by have := q.positive; positivity) (by simp)
  have fan : fanCost j.t.size * ε < q.e/3 := by
    rw [show q.e/3 = ε*(fanCost j.t.size+1) from
      (div_mul_cancel₀ _ (by positivity)).symm]
    linarith
  obtain ⟨ξ,x,modulus⟩ := pad V F H ep

  apply D.epoch.eventually_iff.mpr
  filter_upwards [o,vd.sync,frozen,D.epoch.eventually_iff.mp bundle,
      (dialSettings j q D.card).tuned vd sub V,
      forecast vd k q b u,vd.slack.eventually (gt_mem_nhds one_pos),
      ResponseLaw.responsive h.choir τ (j.L+2*H) ε ξ
        (by linarith [j.Lpos]) ep x]
    with i traces sync freeze stock tuned f slack resp

  obtain ⟨C,cp,resp⟩ := resp
  have tuned := tuned (θ i)
  have stock' : ∀ᶠ l in (D.epoch.inn i).f,
      BundleWeave S (D.tray i) (c l) (w l) (w₀ l) := by
    filter_upwards [stock,sync] with l k s
    exact k.congr s.badges.symm

  let p : Delta := ⟨j.L,C,H,ε,ξ,j.Lpos,cp,hp,ep,x,τ,j.t⟩
  have spring : Spring S (t.design.seq i) p (D.tray i) F := by
    have ma : a.ticket i ∈ D.tray i := mem_image_of_mem _ m
    refine ⟨h.sub,resp,tuned.toCalendar,le_rfl,_,ma,u',tuned.tall ma, ?_⟩
    intro _ k
    obtain ⟨c,n,rfl⟩ := mem_image.mp k
    simp [Card.ticket, h.choir.tempo a m, h.choir.tempo c n]
  let z : Lake (D.epoch.inn i) N S (t.design.seq i) p (D.tray i) F q :=
    ⟨⟨_,c,r,w,w₀,_,stock'.mono (fun _ k => k.stock),stock'.mono (fun _ k => k.keeps),
      traces.1,traces.2,modulus (θ i)⟩,spring,stock',rfl,eq,fan⟩
  have card : (D.tray i).card ≤ D.card := card_image_le
  filter_upwards [roll h.nonempty vol j q g card tuned f slack.le z rfl rfl rfl,
    sync, freeze] with l k s fr
  rw [fr]
  exact s.checks k

theorem make : LagoonLaw where
  positive := by
    intro I U N _ S D t F r c w v h
    obtain ⟨w₀,V,θ,t₀,τ,k₀,vol,k,o⟩ := h.traces
    have bundle : ∀ᶠ i in U.f, BundleWeave S (D.tray i) (c i) (w i) (w₀ i) := by
      filter_upwards [k₀,h.stock] with i x y
      exact ⟨x.1,y.1,y.2,x.2.1,x.2.2⟩
    refine ⟨h.continuous, ?_⟩
    intro R ε d epos dpos
    let j : Job := ⟨max R 1,ε/5,d,t₀,by positivity,by positivity,dpos⟩
    refine ⟨j.η,j.ηpos,j.count,?_⟩
    rw [show ε = 5*j.e by change _ = 5*(ε/5); ring]
    exact (siblingYear h bundle vol k j τ o).mono fun _ a => checks_mono (le_max_left ..) a

end Lagoon
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
