module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Grove
public import OAI.NumberTheory.Langlands.LatticeModifications.Catkin.Program

@[expose] public noncomputable section

/-!
## Playbill — Billing the table

Given a Master, place a playbill recording static parameters
that will control the right to transfer offers.
For each approved radio channel with slab a Bib window,
a reading contributing positive tips produces actual frames;
they justify coupon billing at aligned offsets.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open Patch MGL FieldSetup Scope Wall Insertion Catkin Kettle _root_.CategoryTheory

attribute [local instance_reducible] Roster.duo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {L : Patch l} {h : L.Fit}

section

variable {K : Type}

/-- Recovered frames at one raw pose in a show. -/
structure Act (P : Program h K) (Ω : Anchor.Plaque S)
    (ρ add : ℝ) (balance : K → ℝ)
    (x : Bool → l.RootDay L.q.shape) (d : Bool → AutoSpace S.n F) (v : Bank K) where
  shift : Bool → l.J
  y : Bool → DayFrame l L.q.shape
  synch (i) : Tags.String.Synch P.t (l.dayShift (shift i) (x i)) (y i).string
  located : P.Located Ω ρ (fun i => Program.after (shift i) (d i)) (fun i => (y i).string)
  top : v.top + add ≤ P.height ρ
  coupon {X} : Pitch.Duo (y false) (y true) X →
    ∀ k, ∃ exact_ bill,
      Tiara.Read P.D P.K₀ (P.o k) P.ranking ρ X exact_ bill ∧
      v.share add k - balance k ≤ ρ * bill ∧
      (¬ (v.tip k).Flat →
        exact_ = true ∧ 0 ≤ bill ∧ v.share add k - balance k = ρ * bill)

def Performance (P : Program h K) (Ω : Anchor.Plaque S)
    (ρ add : ℝ) (B : Slate L K) : Prop :=
  ∃ balance, (∀ k, 0 ≤ balance k) ∧
    ∀ x d, (B x d).Active → Nonempty (Act P Ω ρ add balance x d (B x d))

lemma duo (y : Bool → DayFrame l L.q.shape)
    {hs : Bool → MGL S.n (Adele F)} {g}
    (offset : hs true = hs false * Offset.adel g) :
    Pitch.Duo (T:=h.tiara) (y false) (y true)
      (fun d => (l.dawn _).mount (y (L.lane d)) (hs (L.lane d))) where
  desk d := ⟨_,_,by cases L.lane d <;> simp, rfl⟩
  dock := ⟨_,_,_,offset, by rw [h.lane_dock]; rfl, by rw [h.lane_dock]; rfl⟩

end

/-- Static parameters. -/
structure Showplace (L : Patch l) where
  N : ℕ
  L₀ : ℝ
  s : Button l
  price : ℝ
  g₀ : Offset S.n F
  G : Set (AutoSpace S.n F)
  Y : Set (l.RootDay L.q.shape)
  step : ℝ

abbrev Patch.Fit.Band (h : L.Fit) :=
  Staffing (l:=l) (a:=L.q.shape) (h.legal.neutral false) h.tiara

/-- Meter issue license. -/
def YearRound (h : L.Fit) {b : ℕ} (r : h.tiara.marks.Ranking b) (N : ℕ) (L₀ K : ℝ) : Prop :=
  ∀ F₀ H, IsCompact H → YearlyPies (h.tiara.Issues l r N L₀ K F₀ H)

namespace Master

variable {O : Layer h.shape}
    {f : Fan h.shape} {w : f.Wrap} {h₁ : (1:ℕ∞) ≤ O.level}
    {U : h.Band} {b : ℕ}
    {I J C : Type} {m : Sap (l:=l) (a:=L.q.shape) (h:=h.legal.neutral false) w h₁ I}

variable (M : Master U m b J C)
    [LinearOrder J] [Fintype J] [LinearOrder C]

def add (ρ : ℝ) := ρ * M.D.supplement

def playbill (d : Showplace L) : Program h M.Cut where
  a := U.s.a
  g₀ := d.g₀
  G := d.G
  Y := d.Y
  γ := M.ζ
  t := d.s.through
  reach := M.D.D-1
  j := d.price
  κ := M.D.κ
  step := d.step
  b := b
  D := d.N
  L₀ := d.L₀
  K₀ := M.q.K
  ranking := M.q.rank
  J k := k.paid
  o := M.q.order

variable [Fintype C] [Nonempty C] [LinearOrder I] [IsIso O.forget] {M} {d : Showplace L}

lemma Clear.good [Finite I] {g c}
    (t : M.Clear d.N d.price g c)
    (book : L.Booked U d.price)
    (ready : U.Ready b d.N d.L₀)
    (years : YearRound h M.q.rank d.N d.L₀ M.q.K)
    (pos : 0 < d.price)
    (step : 0 < d.step)
    (compact : IsCompact d.G) (finite : d.Y.Finite) :
    (M.playbill d).Good := by
  obtain ⟨B,reg,bp⟩ := ((M.q.regular ready t.rate t.fit).and
    (Filter.eventually_gt_atTop 0)).exists
  exact ⟨⟨U.s.common,book.keeps⟩,compact,finite,t.pos,d.s.through_pos,
    sub_pos.mpr (lt_of_lt_of_le (by norm_num) t.fit.depth), pos,t.fit.κ,step,
    fun _ => years _ _ isCompact_singleton,
    fun _ _ => ⟨B,bp,reg _ _⟩,
    fun k i => (M.q.use k t.fit.small_.sigma.le t.unit i (ready.nonneg i)).trans_lt
      (book.use i)⟩


variable {Ω : Anchor.Plaque S} {g u η : ℝ}
    {a : h.Bud} {x : Bool → l.RootDay L.q.shape} {label : Bool → AutoSpace S.n F}
    {stripe : Bib a d.s (M.ζ*u) d.G Ω η}
    (on_ : M.On d.N g u)

local notation "pair" => (fun i : Both => x (Prod.fst i))
local notation "dp" => (fun i : Both => label (Prod.fst i))
local notation "read" => Wax.prices (L:=l.setting Both) (M.wax u) d.s a stripe.band.A g (M.ζ*u) pair (l.ballot Both dp)
local notation "ρ" => (d.s.v*u)

include on_

lemma On.balance (k) : 0 ≤ M.q.balance k := by
  obtain ⟨_,bc⟩ := on_.plays
  have clean := bc.ready.clean
  exact (bc.pitch.fits clean.toFit clean.unit).balance k

variable [Nonempty J] [Fintype I] [Nonempty I]
    [HaveRep] [HaveBridge] [HaveLocale] [HarnessLaw h.shape]

lemma act {c}
    (t : M.Clear d.N d.price g c)
    (cl : CastelLaw) (speed : U.w = L.w)
    (note_in : note a ∈ d.Y)
    (good : (M.wax u).Approved d.s a (L:=l.setting Both) stripe.band.A g (M.ζ*u))
    {v : Bank M.Cut} (top : v.top = read none)
    (tips : v.tip = tip read)
    (active : v.Active) :
    Nonempty (Act (M.playbill d) Ω ρ (M.add ρ) (fun k => ρ * M.q.balance k)
      x label v) := by
  obtain ⟨k,n⟩ := active
  rw [tips] at n
  rcases good.receipt pair (l.ballot Both dp) with z|⟨⟨q⟩⟩
  · have e : read = 0 := funext fun _ => congrFun z _
    rw [e] at n
    exact (n ⟨rfl,rfl⟩).elim
  have lit := q.lit good (q.active n)
  have root := q.root good (q.active n)
  obtain ⟨j,synch,base,blur⟩ :=
    stripe.aligned root q.i (q.heard good (q.active n)) q.win
  obtain ⟨_,bc⟩ := on_.plays
  have op := bc.play cl d.s (q.j.across good.leap) q.e lit
  have pp := (mul_pos d.s.pos on_.threshold.upos).le
  have offer : v.top + M.add ρ = ρ * q.say.offer M.D :=
    (congrArg (·+_) (top.trans q.top)).trans (mul_add ..).symm
  refine ⟨⟨fun i => j (i,()), fun i => q.j.x (i,()),
    fun i => (synch (i,())).link, ⟨base,blur,?_,?_⟩,?_,?_⟩⟩
  · rw [← speed]
    obtain ⟨du⟩ := op.duplex
    exact du.contact
  · intro i
    refine ⟨_,note_in,?_⟩
    rw [show (M.playbill d).γ * ρ = (M.ζ*u)*d.s.v by
      change M.ζ * _ = _; ring]
    exact (root.symm (i,())).link
  · change _ ≤ d.price * ((M.D.D-1)*ρ)
    rw [offer, ← mul_assoc, mul_comm _ (d.s.v*u)]
    exact mul_le_mul_of_nonneg_left ((lit.bound t.fit).trans t.peak) pp
  · intro X duo k
    obtain ⟨w,e,read_,low,eq⟩ := op.certifies duo k
    unfold Bank.share
    rw [offer,tips]
    have apex : (tip read k).apex = ρ * (q.say.tip M.D k).apex := congrArg Tip.apex (q.charges k)
    rw [apex, ← mul_sub, ← mul_sub]
    exact ⟨e,w,read_, mul_le_mul_of_nonneg_left low pp,
      fun n => let ⟨bill,yes,pos⟩ := eq (q.active n); ⟨yes,pos,congrArg _ bill⟩⟩

end Master
end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Rehearsal

Given the velocity fan and nominal dial, book an earning show at
all high enough levels.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open AG Space FieldSetup Scope Wall Crochet _root_.CategoryTheory Filter Real

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}

def Steady (l : S.Scope p) : Prop :=
  ∀ᶠ N : ℕ in atTop, l.perm ^ N = 1 →
    ∃ b ℓ, Deal l N b ℓ ∧ l.MeterSize b N

private lemma small {σ : ℝ} (pos : 0 < σ) :
    ∀ᶠ N : ℕ in atTop, ∀ b, l.MeterSize b N → Tiara.surcharge p b N ≤ σ := by
  have pp : 1 < (p:ℝ) := by exact_mod_cast p.property.one_lt
  have grow := tendsto_sqrt_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt pp)
  filter_upwards [grow.eventually (eventually_ge_atTop 2),
    grow.eventually (eventually_ge_atTop σ⁻¹)] with N ge high b size
  let x := √((p:ℝ)^N)
  have xx : x * x = (p:ℝ)^N := mul_self_sqrt (by positivity)
  change 2 ≤ x at ge
  change σ⁻¹ ≤ x at high
  have lo : x/2 ≤ σ*((p:ℝ)^N-1) :=
    calc
      _ ≤ (σ*x)*(x/2) :=
        le_mul_of_one_le_left (by linarith) ((inv_le_iff_one_le_mul₀' pos).mp high)
      _ = σ*(x*x/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) pos.le
  have broad : 10 * (2*b+1:ℝ) ≤ x := size.large
  exact (div_le_iff₀ (show 0 < (p:ℝ)^N-1 by nlinarith)).mpr (by linarith)

lemma Steady.schedule (st : Steady l) {σ} (pos : 0 < σ) :
    ∃ N b ℓ, Deal l N b ℓ ∧ l.MeterSize b N ∧ Tiara.surcharge p b N ≤ σ := by
  obtain ⟨n,high⟩ := eventually_atTop.mp (st.and (small (l:=l) pos))
  let N := orderOf l.perm * n
  obtain ⟨early,tiny⟩ := high N (Nat.le_mul_of_pos_left n (orderOf_pos _))
  obtain ⟨b,ℓ,deal,size⟩ := early (by simp [N,pow_mul])
  exact ⟨_,_,_,deal,size,tiny b size⟩

namespace Patch

variable {L : Patch l}

abbrev Fit.pKey (h : L.Fit) : Neutral l.perm (L.q.shape.profile false).word :=
  h.legal.neutral false

lemma Fit.panel (h : L.Fit) (j) : 0 < h.shape.panelDim j := by
  exact (h.positive _).trans_eq (beam_dim (l:=l) (a:=L.q.shape) h.pKey j)

lemma Fit.dim_pos (h : L.Fit) : 0 < h.shape.dim :=
  h.panels.trans_eq (beam_total (l:=l) (a:=L.q.shape) h.pKey).symm

lemma Fit.equipped (h : L.Fit) : Equipped h h.tiara :=
  ⟨h.tiara_good,fun _ => rfl,fun _ => rfl⟩

/-- After choosing unary width usage, the studio can start at all
high enough levels with good fees. -/
structure ReadyAt {h : L.Fit} {f : Fan h.shape}
    (U : h.Band) (w : f.Wrap) (j : ℝ) (ℓ : ℕ) : Prop where
  book : L.Booked U j
  go {O : Layer h.shape} [NeZero O.level] [IsIso O.forget]
    (high : ℓ ≤ O.level) (h₁ : (1:ℕ∞) ≤ O.level) :
    (w.sailModel O h₁).Season h.shape.sailDim →
    (w.yachtModel O h₁).Season h.shape.dim →
    ∃ b N L₀ K rank,
      U.Ready b N L₀ ∧ YearRound h rank N L₀ K ∧
      Studio U w h₁ N (b:=b) rank K j

def Rehearsal (h : L.Fit) : Prop :=
  ∃ f : Fan h.shape,
    ∀ (d : f.Dial) (w : f.Wrap) (j : ℝ), 0 < j → j ≤ L.aperture →
      ∀ target < L.volume j, ∃ U : h.Band, ∃ ℓ,
        target < U.gross d ∧ ReadyAt U w j ℓ

variable (h : L.Fit) [WingIsolation (l.roster Unit)] [RoomLaw (l.roster Unit)]
    [ChartDimAPI (l.roster Unit).k] [MeadowQP (l.roster Unit).toGround]
    [EndsAPI h.shape] [MatteAPI h.shape] [LoomAPI h.shape]
    [MintPlane l]
    [TablesLaw h.shape] [HarnessLaw h.shape] [BanquetLaw h.shape]
    [Tiara.TransferAPI]

lemma rehearse (st : Steady l) (rat : L.Rational) : Rehearsal h := by
  obtain ⟨f,speed⟩ := velocity (l:=l) (a:=L.q.shape) h.pKey h.span.native rat
  refine ⟨f,?_⟩
  intro d w j low high target slack
  obtain ⟨U,book,cost⟩ := approaches (h:=h.pKey) h.equipped d
    (funext fun _ => speed.speed _) (beam_dim _) rat low high slack
  obtain ⟨σ,pos,L₀,one,ready⟩ := book.clear
  obtain ⟨N,b,ℓ,deal,size,cheap⟩ := st.schedule pos
  obtain ⟨rank,ok⟩ := Tiara.TransferAPI.yearly size h.tiara_good
  obtain ⟨K,k,year⟩ := ok L₀ one
  refine ⟨U,ℓ,cost,book,?_⟩
  intro O _ _ level h₁ sail yacht
  refine ⟨b,N,L₀,K,rank,ready _ _ cheap,year,?_⟩
  refine studio (U:=U) h.dim_pos h.panel (by rw [book.speed]; exact speed)
    (h.tiara_good.ordered (h.tiara.dock false)) ?_ book.leaves book.ca book.cj book.chi book.cash
    deal (by exact_mod_cast level) rank (one_pos.trans_le k) sail yacht
  rw [h.equipped.hub,book.speed]
  exact h.span

end Patch
end OAI.NumberTheory.Langlands.LatticeModifications.Link
