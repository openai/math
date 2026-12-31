module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Playbill
public import OAI.NumberTheory.Langlands.LatticeModifications.Catkin.Law
public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Fridge
import OAI.NumberTheory.Langlands.Jordan.Subdivision

/-!
# Economics of a bite

Book a license earning enough according to nominal volume, specify static
prices for Pie redemption, then tune the unit for actual earnings at bounded tier.
Main assembly here: `play`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch

open Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {L : Patch l} {h : L.Fit}


open Catkin Kettle _root_.CategoryTheory

attribute [local instance_reducible] Roster.duo

section
variable {O : Layer h.shape} [IsIso O.forget]
  {f : Fan h.shape} {w : f.Wrap} {h₁ : (1:ℕ∞) ≤ O.level}
  {U : h.Band} {b : ℕ} {A I J C : Type}
  [LinearOrder J] [Fintype J] [Nonempty J]
  [LinearOrder I] [Fintype I] [Nonempty I]
  [LinearOrder C] [Fintype C] [Nonempty C] [Fintype A]
  {m : Sap (l:=l) (a:=L.q.shape) (h:=h.legal.neutral false) w h₁ I}
  {M : Master U m b J C}
  {B : A → h.Bud}
  {g c money u η : ℝ} {d : Showplace L}
  [HaveRep] [HaveBridge] [HaveLocale] [HarnessLaw h.shape] [PlumbAxleLaw h.shape]

/-- Billing the table. A nonflat tip there points to a paying serving. -/
lemma performance {Ω : Anchor.Plaque S}
    (seed : M.Seeded d.N B d.price money g c)
    (orchard : Orchard B O.level)
    (startup : M.On d.N g u)
    (leap : LeapLaw h.shape l.field)
    (cl : CastelLaw) (speed : U.w = L.w)
    (root : ∀ i, note (B i) ∈ d.Y)
    {stripe : ∀ i, Bib (B i) d.s (M.ζ*u) d.G Ω η}
    {snack : A → Serving (l.setting Both) h.shape.duo l.field M.Cut}
    {κ H}
    (prep : ∀ i, (snack i).Prepared d.s.t d.s.v κ money H
      (target (B i)) (stripe i).band.A)
    (price : ∀ i, (snack i).price =
      (M.wax u).prices d.s (B i) (stripe i).band.A g (M.ζ*u)) :

    Performance (M.playbill d) Ω (d.s.v*u) (M.add (d.s.v*u))
      (slate h snack) := by
  refine ⟨fun k => (d.s.v*u) * M.q.balance k,fun k =>
    mul_nonneg (mul_pos d.s.pos startup.threshold.upos).le
      (Master.On.balance (d:=d) startup k),?_⟩
  intro x label
  dsimp only [slate,bank]
  rcases table_cases (S:=h.shape) (F:=l.field) orchard prep
    (fun i => x i.1) (l.ballot Both (fun i => label i.1))
    with z | ⟨i,eq⟩
  · rw [z]
    rintro ⟨_,n⟩
    exact (n ⟨rfl,rfl⟩).elim
  · rw [eq,price]
    exact Master.act (stripe:=stripe i) startup seed.toClear cl speed (root i)
      (seed.approved startup leap (stripe i).air) rfl rfl

end



lemma rawPass {K : Type} {P : Program h K} {Ω : Anchor.Plaque S}
    {ρ add : ℝ} {B : Slate L K} (perf : Performance P Ω ρ add B) :
    P.RawPass Ω ρ add B := by
  obtain ⟨balance,pos,go⟩ := perf
  refine ⟨balance,pos,?_⟩
  intro x d active
  obtain ⟨q⟩ := go x d active
  refine ⟨q.shift,_,q.synch,q.located,q.top,?_⟩
  intro hs offset
  exact ⟨fun i => (l.dawn _).mount (q.y i) (hs i), fun _ => rfl,
    fun _ => (l.dawn _).presents_mount .., q.coupon (duo q.y offset)⟩

open Insertion Filter _root_.Topology

/-- Leaving room for clipping and width losses. -/
structure Affordable (n : ℕ) (target gross step η : ℝ) : Prop where
  pos : 0 < step
  room : 0 ≤ 1-step-step^2
  positive : 0 ≤ η
  small : η < 1
  earns : (1+step*2)*target ≤ (1-step-step^2)^n * η * gross

lemma affordable (n : ℕ) {target gross : ℝ} (h : target < gross) :
    ∃ step η, Affordable n target gross step η := by
  have u : ∀ᶠ x : ℝ in 𝓝 0, (1+x*2)*target < (1-x-x^2)^n * (1-x) * gross :=
    show {x : ℝ | (1+x*2)*target < (1-x-x^2)^n * (1-x) * gross} ∈ 𝓝 0 from
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa using h)
  obtain ⟨x,⟨low,high⟩,e⟩ := ((eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)))).and
    (u.filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0)))).exists
  change 0 < x at low
  exact ⟨x,1-x,low, by nlinarith, by linarith, by linarith, e.le⟩

lemma start {P : ℝ → Prop} {v reach depth cap : ℝ}
    (runs : ∀ᶠ x in 𝓝[>] (0:ℝ), Till.Cash x → P x)
    (hd : 0 < depth) (hc : 0 < cap) :
    ∃ x > 0, P x ∧ v*x ≤ cap ∧ reach*(v*x) ≤ depth := by
  have c : ContinuousAt (fun x => v*x) (0:ℝ) := by fun_prop
  have d : ContinuousAt (fun x => reach*(v*x)) (0:ℝ) := by fun_prop
  obtain ⟨x,p,q,t,hc,hd⟩ := Till.exists_cash_scale (runs.and
    (((c.eventually (eventually_le_nhds (show v*0 < cap by simpa using hc))).and
      (d.eventually (eventually_le_nhds (show reach*(v*0) < depth by simpa using hd)))).filter_mono
      nhdsWithin_le_nhds))
  exact ⟨x,p,t q,hc,hd⟩

lemma Affordable.charge {n : ℕ} {target gross step η}
    (p : Affordable n target gross step η)
    {σ μ area} (s : 0 ≤ σ) (m : 0 ≤ μ) (a : 0 ≤ area) :
    raise step μ * (σ * area * target) ≤
      σ * (step * μ * (1-step-step^2)^n * (η*area*gross)) :=
  calc
    _ = (σ*area*(step*μ)) * ((1+step*2)*target) := by unfold raise; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left p.earns
      (mul_nonneg (mul_nonneg s a) (mul_nonneg p.pos.le m))).trans_eq (by ring)

open MGL

lemma via_neighborhoods {P : Anchor.Plaque S → Prop}
    (h : ∀ g : Offset S.n F, ∃ V ∈ 𝓝 g,
      ∀ Ω : Anchor.Plaque S, (Ω : Set (Offset S.n F)) ⊆ V → P Ω) :
    ∀ᶠ Ω in Mask.tiny, P Ω := by
  choose V nh go using h
  refine Mask.eventually_tiny.mpr fun Ω => (Mask.eventually_bits Ω).mpr ?_
  filter_upwards [Jordan.eventually_small Ω V (fun x _ => nh x)] with p hp m mem
  obtain ⟨x,_,u⟩ := hp m mem
  exact go x _ (subset_closure.trans u)


section
def light (b : Button l) : Spark l := ⟨b.t,b.ne,b.small⟩
def lit (s : Spark l) : Button l := ⟨s.t,s.v,s.pos,s.ne,rfl⟩
lemma light_v (b : Button l) : (light b).v = b.v := b.value

variable {O : Layer h.shape} {f : Fan h.shape} {w : f.Wrap} {d : f.Dial}
  {h₁ : (1:ℕ∞) ≤ O.level}
  {A : Type} [Fintype A] {B : A → h.Bud}
  [GenericKit.{0}] {N : LabelKit} {R : RateAtlas N} [Serre.Available.{0}]
  {H : Fleet R p}
  {depth ε D δ : ℝ} {n : ℕ}

/-- Any heated meal and redeemed prices satisfying the rate conditions yield a nibble. -/
lemma nibble {K : Type} [Fintype K] {P : Program h K} {m : Meal w h₁ B K} {s : Spark l}
    {ρ add} (afford : Affordable (h.shape.dim + h.shape.dim) (L.volume P.j - ε)
      (m.m.target d) P.step m.η)
    (good : P.Good)
    (heats : m.Heats H s d P.a depth D)
    (force : P.Forces H depth δ ρ m.Ω n)
    (pass : Performance P m.Ω ρ add (slate h m.g))
    (top : P.height ρ ≤ m.H)
    (through : P.t = s.v / 4)
    (margin : P.κ * ρ = m.margin s)
    (pos : 0 < ρ)
    (small : δ ≤ min D P.a) :
    L.Nibble H depth δ P.j ε m.Ω (P.depth ρ) (raise P.step (P.κ*ρ)) n := by
  intro I y U _ r A T hr ar hv v width _ _
  obtain ⟨dmax,tiny⟩ := le_min_iff.mp small
  obtain ⟨del⟩ := ar.delete (sub_pos.mpr good.fraction.2) (sub_le_sub_left tiny _)
  have art := heats afford.pos.le afford.room add dmax T hr ar hv v width del
  refine le_trans ?_ (force T hr ar hv v width del _ _ _ (r.s0.sigma A * m.charge s d P.step)
    top (rawPass pass) (by rw [through,margin]; exact art))
  rw [Meal.charge, ← margin]
  exact afford.charge (by positivity) (mul_pos good.κ pos).le MeasureTheory.measureReal_nonneg


/-- Localized bite. -/
def Promise (L : Patch l) (H : Fleet R p) (depth j ε maxDepth : ℝ)
    (g₀ : Offset S.n F) : Prop :=
  ∃ V ∈ 𝓝 g₀, ∀ Ω : Anchor.Plaque S, (Ω : Set (Offset S.n F)) ⊆ V →
    ∃ δ > 0, ∃ t ∈ Set.Ioc 0 maxDepth, ∃ a > 0, ∃ n, L.Nibble H depth δ j ε Ω t a n

variable [IsIso O.forget]
  {U : h.Band} {b : ℕ} {I J C : Type}
  [LinearOrder J] [Fintype J] [Nonempty J]
  [LinearOrder I] [Fintype I] [Nonempty I]
  [LinearOrder C] [Fintype C] [Nonempty C]
  {m : Sap (l:=l) (a:=L.q.shape) (h:=h.legal.neutral false) w h₁ I}
  {M : Master U m b J C}
  {g c money η maxDepth : ℝ} {x : Showplace L}
  [HaveRep] [HaveBridge] [HaveLocale] [HarnessLaw h.shape] [PlumbAxleLaw h.shape]
  [DeputyLaw h.shape.duo]

/-- Seeded studio earning enough: promise via static playbill, then tune the unit. -/
lemma promise
    (seed : M.Seeded x.N B x.price money g c)
    (good : (M.playbill x).Good)
    (orchard : Orchard B O.level)
    (leap : LeapLaw h.shape l.field)
    (cl : CastelLaw) (speed : U.w = L.w)
    (root : ∀ i, note (B i) ∈ x.Y)
    (afford : Affordable (h.shape.dim + h.shape.dim) (L.volume x.price - ε) (U.gross d) x.step η)
    (law : Catkin.Law H l)
    (pos : 0 < depth) (bound : 0 < maxDepth)
    (broad : 0 < D)
    (hot : ∀ t : Meal w h₁ B M.Cut, t.Prepared (light x.s) money →
      t.Heats H (light x.s) d U.s.a depth D)
    {V} (window : V ∈ 𝓝 x.g₀)
    (bib : ∀ Ω : Anchor.Plaque S, (Ω : Set (Offset S.n F)) ⊆ V →
      ∀ i s r, 0 < r → Nonempty (Bib (B i) s r x.G Ω η)) :
    Promise L H depth x.price ε maxDepth x.g₀ := by
  let P := M.playbill x
  obtain ⟨r,rp,up⟩ := law P good depth pos
  obtain ⟨u,pu,startup,low,short⟩ :=
    start (v:=x.s.v) (reach:=P.reach) seed.starts bound rp
  let ρ := x.s.v * u
  have pp := mul_pos x.s.pos pu
  have bite : 0 < raise P.step (P.κ*ρ) := by
    have := good.step
    have := mul_pos good.κ pp
    unfold raise
    positivity
  obtain ⟨V',nh,k,kp,n,force⟩ := up ρ ⟨pp,low⟩
  let δ := min k (min D P.a)
  have dp : 0 < δ := lt_min kp (lt_min broad good.fraction.1)
  have deep : 0 < P.depth ρ := mul_pos good.reach pp
  let top := max (P.height ρ) (ρ*money)
  refine ⟨V ∩ V',inter_mem window nh,fun Ω sub =>
    ⟨δ,dp,_,⟨deep,short⟩,_,bite,n,?_⟩⟩
  let stripe i := (bib Ω (sub.trans Set.inter_subset_left) i x.s _ (mul_pos seed.pos pu)).some
  obtain ⟨menu,fee,snack,ready,κ,tgt,prep,season,price⟩ :=
    seed.cater startup leap (H:=top) (le_max_right ..) (fun i => (stripe i).air)
  have perf := performance seed orchard startup leap cl speed root
    (stripe:=stripe) prep price
  let t : Meal w h₁ B M.Cut :=
    ⟨menu,Ω,η,top,_,_,fun i => (stripe i).band,snack⟩
  have pre : t.Prepared (light x.s) money :=
    ⟨afford.positive,(mul_pos good.j deep).le.trans (le_max_left ..),
      (mul_pos pu good.κ).le.trans_eq κ.symm,ready,
      fun i => by rw [light_v]; exact prep i,
      fee,season⟩
  rw [← tgt d] at afford
  intro I y U _ r A T
  refine nibble (ε:=ε) (δ:=δ) (n:=n) (m:=t) (P:=P) afford good (hot t pre)
    (force Ω (sub.trans Set.inter_subset_right) δ ⟨dp,min_le_left ..⟩)
    perf (le_max_left ..) ?_ ?_ pp (min_le_right ..) T
  · rw [light_v]; rfl
  · rw [Meal.margin,light_v]
    change M.D.κ * (x.s.v*u) = _ * menu.κ
    rw [κ]
    ring

end

variable [HaveRep] [HaveBridge] [HaveLocale] [HarnessLaw h.shape] [PlumbAxleLaw h.shape]
  [DeputyLaw h.shape.duo]
  [GenericKit.{0}] {N : LabelKit} {R : RateAtlas N} [Serre.Available.{0}]
  {H : Fleet R p}

/-- Early preparations at a high layer; produce the seats for a promise. -/
lemma play
    (sound : Soundproof h) (apron : l.ApronWide)
    (rehearsal : Rehearsal h)
    (fridge : Fridge H l)
    (law : Catkin.Law H l)
    (cl : CastelLaw) :
    L.Bite H := by
  intro depth pos j hp ε pe maxDepth bound
  obtain ⟨f,run⟩ := rehearsal
  obtain ⟨w,d,n,cold⟩ := fridge h f
  obtain ⟨U,ℓ,cost,ready⟩ := run d w j hp.1 hp.2.le (L.volume j - ε) (sub_lt_self _ pe)
  obtain ⟨step,η,afford⟩ := affordable (h.shape.dim + h.shape.dim) cost
  obtain ⟨s,_,D,broad,warm⟩ := cold.high _ ⟨U.s.common,ready.book.keeps⟩ depth pos
  let k := max n (max ℓ 1)
  let O := Layer.plain h.shape k
  have nz : 1 ≤ O.level := (le_max_right ..).trans (le_max_right ..)
  have : NeZero O.level := ⟨(Nat.succ_le_iff.mp nz).ne'⟩
  have : IsIso O.forget := inferInstanceAs (IsIso (𝟙 O.space))
  have one : (1:ℕ∞) ≤ O.level := by exact_mod_cast nz
  obtain ⟨sail,yacht⟩ := cold.seasons k (le_max_left ..) one
  obtain ⟨b,N,L₀,K,rank,val,years,n',B,orchard,stud⟩ :=
    ready.go (O:=O) ((le_max_left ..).trans (le_max_right ..)) one sail yacht
  obtain ⟨money,v,hot⟩ := warm k (le_max_left ..) one B orchard
  obtain ⟨I,J,C,_,_,_,_,_,_,_,_,_,m,M,g,c,seed,rfl,rfl⟩ := stud money v
  refine via_neighborhoods fun g₀ =>
    show Promise L H depth j ε maxDepth g₀ from ?_
  obtain ⟨G,compact,V,win,bib⟩ :=
    seats sound apron B (fun _ => cold.co _) afford.small g₀
  let x : Showplace L := ⟨N,L₀,lit s,j,g₀,G,Set.range (fun i => note (h:=h) (B i)),step⟩
  have good : (M.playbill (h:=h) x).Good :=
    seed.toClear.good ready.book val years hp.1 afford.pos compact (Set.finite_range _)
  exact promise (x:=x) seed good orchard (leapLaw ..) cl ready.book.speed
    (fun i => ⟨i,rfl⟩) afford law pos bound broad hot win bib

end OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch
