module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Wedge
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Master
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Tower
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ends
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Matte
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed

@[expose] public noncomputable section

/-!
## Grove — The working grove

Orchard and loom at the sail. Establish the inputs needed for
broadcasting from a choir, except the stiffness-dependent well slope.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open Wall AG Space _root_.CategoryTheory _root_.OAI.NumberTheory.Langlands.CategoryTheory Insertion Canteen

section

open Shape

variable {R : Roster} {S : Shape R} {O : Layer S} [IsIso O.forget]
    {f : Fan S} {w : f.Wrap} {h : (1:ℕ∞) ≤ O.level}
    [ChartDimAPI R.k] [MeadowQP R.toGround]

lemma local_perfect [NeZero O.level] {X : Special O}
    (rep : PQPRep X.map) :
    PerfectLocal R.p X.space ∧ PerfectLocal R.p X.gd.arr := by
  have : IsIso O.spBase := by
    rw [Space.isIso_iff_bijective]
    intro A
    have e := (Space.isIso_iff_bijective O.forget).mp inferInstance A
    constructor
    · intro x y eq
      exact Subtype.ext (e.injective (Prod.ext (x.2.trans y.2.symm) eq))
    · intro x
      obtain ⟨y,hy⟩ := e.surjective ((0 : R.Coord A),x)
      exact ⟨⟨y,congrArg Prod.fst hy⟩,congrArg Prod.snd hy⟩
  have pqp := rep (.id_horiz _) (PerfectQP.of_iso (asIso O.spBase) flightPQP)
  have := pqp.qcSepScheme
  have := pqp.charted.isPerfect R.p
  refine ⟨inferInstance,?_⟩
  exact IsPullback.perfectLocal _ X.equivariant_base.actor_cart

local notation "X" => w.sailModel O h

structure Grove (w : f.Wrap) (h : (1:ℕ∞) ≤ O.level) (I : Type) where
  m : Loom (w.sailModel O h).farm (Option S.Panel) I
  r : (w.sailModel O h).farm.Ladder
  count : ℕ
  b : Fin count → Wall.Badge S R.home
  c : ℝ

namespace Grove

variable {I : Type} [LinearOrder I]

structure Valid (G : Grove w h I)
    (l : Lace (X).special.gd (Option S.Panel) I) : Prop where
  works : G.m.Works l G.r ∅
  rank : S.dim + S.dim + 1 = G.m.F.r + Fintype.card (Option S.Panel)
  orchard : Orchard G.b O.level
  planted : Planted G.m.toBean G.b
  stiff (i) : Stiff G.m.toBean (G.b i) G.c
  pos : 0 < G.c

variable [NeZero O.level] [WingIsolation R] [RoomLaw R]
    [EndsAPI S] [MatteAPI S] [LoomAPI S]

lemma plant [Finite I]
    (pan : ∀ i, 0 < S.panelDim i)
    (season : (X).Season S.sailDim)
    {l} (valid : Lace.Valid l) : ∃ G : Grove w h I, G.Valid l := by
  have base := MatteAPI.base season.climate season.day
  obtain ⟨r,d,e⟩ := EndsAPI.choose _ base.special season.dim_sp
  obtain ⟨m,made⟩ := LoomAPI.weave base r ∅ ⟨Set.finite_empty,fun _ h => h.elim⟩ valid
  obtain ⟨N,b,orchard,roots⟩ := made.orchard e
  let map := (X).map ≫ O.base
  have pr : (X).spIncl ≫ map = (X).special.base := by
    dsimp only [map]
    rw [← Category.assoc]
    exact congrArg (· ≫ O.base) (pb.condition (X).map O.spIncl)
  have low (n) (hn : m.F.dim n = 0) (x)
      (hx : x ∈ (m.proximity n).vanishing) :
      ∃ i,ptMap map x ∈ (b i).canopy O.level := by
    obtain ⟨i,sub⟩ := roots n hn
    obtain ⟨z,hz,rfl⟩ := sub hx
    refine ⟨i,?_⟩
    change ptMap map (ptMap (X).spIncl z) ∈ _
    erw [← ptMap_comp,pr]
    exact hz
  obtain ⟨c,pos,stiff⟩ := exists_stiff (m:=m.toBean) season.proper.rep orchard
    fun n hn => ⟨m.proximity n,fun z => made.reach z n,fun x hx =>
      Set.mem_iUnion.mpr (low n hn x hx)⟩
  have planted : Planted m.toBean b := by
    intro z n hn p
    refine low n hn (z.A.center z.x) (IsLocalRing.le_maximalIdeal ?_)
    intro eq
    rw [made.reach,Farm.testVal,eq,z.A.vIdeal_top] at p
    exact lt_irrefl _ p
  have le : Fintype.card S.Panel ≤ S.dim := by
    simpa [S.sum_panelDim] using
      Finset.sum_le_sum (s:=Finset.univ) fun i _ => (pan i).succ_le
  have rank : S.dim + S.dim + 1 = m.F.r + Fintype.card (Option S.Panel) := by
    rw [made.dimension,d,Shape.sailDim,Fintype.card_option]
    omega
  exact ⟨⟨m,r,N,b,c⟩,made,rank,orchard,planted,stiff,pos⟩

end Grove
end

open FieldSetup Scope Crochet Kettle Axle

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
    {h : Neutral l.perm (a.profile false).word}
    {ι : Type} [Fintype ι] {T : Tiara a ι}
    {O : Layer (a.one false h)} [IsIso O.forget]
    {f : Fan (a.one false h)} {w : f.Wrap} {h₁ : (1:ℕ∞) ≤ O.level}
    {U : Staffing h T} {b : ℕ}

local notation "S₁" => a.one false h
local notation "R₁" => l.roster Unit
local notation "X" => w.sailModel O h₁

abbrev Sap (w : f.Wrap) (h₁ : (1:ℕ∞) ≤ O.level) (I : Type) :=
  Bean (w.sailModel O h₁).farm.param.Touch (Option (Pin h)) I

namespace Master

variable {I J C A : Type} [LinearOrder I]
    [LinearOrder J] [Fintype J] [LinearOrder C] [Fintype C] [Nonempty C]
    {m : Sap w h₁ I}

structure Seeded (M : Master U m b J C) (N : ℕ)
    (B : A → Wall.Badge (S₁) (R₁).home)
    (price money g c : ℝ) : Prop extends M.Clear N price g c where
  dim : M.D.d = (S₁).dim + (S₁).dim
  spend : M.D.d*g ≤ money
  stiff (i) : Stiff m (B i) c
  planted : Planted m B
  feast {u} : M.On N g u →
    ∃ meal : Banquet w h₁ M.D, meal.Ready U.fees m u

abbrev Cut (M : Master U m b J C) := Knot J C M.D.d

attribute [local instance_reducible] Roster.duo

namespace Seeded

variable {M : Master U m b J C}
    {N : ℕ} {B : A → Wall.Badge (a.one false h) (l.roster Unit).home}
    {price money g c} (seed : M.Seeded N B price money g c)
    {L : Setting (l.roster Unit).duo}
    {s : Spring (G:=(l.roster Unit).toGround) l.field}
    {u} (startup : M.On N g u)
    (leap : LeapLaw (a.one false h) l.field)
    [Nonempty J] [Fintype I] [Nonempty I]

include seed startup leap

lemma approved {i W}
    (air : OnAir (B i) (L:=L) W s (M.ζ*u)) :
    (M.wax u).Approved s (B i) W g (M.ζ*u) :=
  let ⟨_,bear⟩ := seed.bearing
  let ⟨_,bc⟩ := startup.plays
  ⟨air,startup.threshold,bc.ready.clearance (seed.stiff _) bear,startup.playful,leap⟩

lemma cater [DeputyLaw (a.one false h).duo] [HarnessLaw (a.one false h)]
    {H} (limit : (s.v*u)*money ≤ H)
    {W : A → Set L.Stone}
    (air : ∀ i, OnAir (B i) (W i) s (M.ζ*u)) :
    ∃ (meal : Menu w h₁ M.Cut) (fee : M.Cut → ℚ)
        (snack : A → Serving L (S₁).duo l.field M.Cut),
      meal.Prepared B ∧
      meal.κ = u*M.D.κ ∧
      (∀ d, meal.target d = U.gross d) ∧
      (∀ i, (snack i).Prepared s.t s.v meal.κ money H (target (B i)) (W i)) ∧
      (∀ i, meal.Seasoned (B i) (snack i) fee) ∧
      (∀ i, (snack i).price = (M.wax u).prices s (B i) (W i) g (M.ζ*u)) := by
  obtain ⟨m,ready⟩ := seed.feast startup
  obtain ⟨_,bc⟩ := startup.plays
  have clean := bc.ready.clean
  have prepared := ready.buffet_prepared clean seed.planted seed.dim
  obtain ⟨c,fee⟩ := M.D.friction_cash clean.cash clean.rat
  have lim : (s.v*u)*(M.D.d*g) ≤ H := le_trans (mul_le_mul_of_nonneg_left seed.spend
    (mul_pos s.pos startup.threshold.upos).le) limit
  choose snack prep season prices using fun i =>
    (seed.approved startup leap (air i)).serves seed.spend lim ready fee
  refine ⟨_,_,snack,prepared,rfl,fun d => ?_,prep,season,prices⟩
  change d.V U.fees (M.D.slope f.speed none) M.D.j = _
  rw [← U.agree seed.speed, seed.simp_]
  rfl

end Seeded
end Master

def Studio (U : Staffing h T) (w : f.Wrap) (h₁ : (1:ℕ∞) ≤ O.level) (N : ℕ)
    (rank : T.marks.Ranking b) (K price : ℝ) : Prop :=
  ∃ n, ∃ B : Fin n → Wall.Badge (S₁) (R₁).home,
    Orchard B O.level ∧
    ∀ money > 0,
      ∃ (I J C : Type)
        (_ : LinearOrder I) (_ : Fintype I) (_ : Nonempty I)
        (_ : LinearOrder J) (_ : Fintype J) (_ : Nonempty J)
        (_ : LinearOrder C) (_ : Fintype C) (_ : Nonempty C)
        (m : Sap w h₁ I) (M : Master U m b J C) (g c : ℝ),
        M.Seeded N B price money g c ∧ M.q.rank = rank ∧ M.q.K = K

variable [NeZero O.level] [WingIsolation (l.roster Unit)] [RoomLaw (l.roster Unit)]
    [ChartDimAPI (l.roster Unit).k] [MeadowQP (l.roster Unit).toGround]
    [EndsAPI (a.one false h)] [MatteAPI (a.one false h)] [LoomAPI (a.one false h)]
    [MintPlane l]
    [TablesLaw (a.one false h)] [HarnessLaw (a.one false h)]
    [BanquetLaw (a.one false h)]

lemma studio {N ℓ price K}
    (pos : 0 < (S₁).dim) (pan : ∀ i, 0 < (S₁).panelDim i)
    (speed : TracksSpeed U.w f)
    (ord : Ordered p a false T.hub)
    (span : S.clock.Spans p (a.order false) T.hub U.w)
    (gap : U.s.due < price)
    (ca : Till.Cash U.s.a) (cj : Till.Cash U.s.j)
    (χ : ∀ v i, 0 < U.χ v i) (cash : ∀ v i, Till.Cash (U.χ v i))
    (deal : Deal l N b ℓ) (level : (ℓ:ℕ∞) ≤ O.level)
    (rank : T.marks.Ranking b) (kp : 0 < K)
    (sail : (X).Season (S₁).sailDim)
    (yacht : (w.yachtModel O h₁).Season (S₁).dim) :
    Studio U w h₁ N rank K price := by
  obtain ⟨local_,arr⟩ : PerfectLocal p.val (X).special.space ∧
      PerfectLocal p.val (X).special.gd.arr :=
    local_perfect sail.proper_special.rep
  obtain ⟨I,lin,fin,ne,choir,val⟩ := Choir.enlist w h₁
    ⟨sail.climate.charted,sail.day.chart,(sail.day.airy.arr sail.day.chart).1⟩
    deal level U χ cash rank
  obtain ⟨G,gv⟩ := Grove.plant pan sail val.valid
  refine ⟨_,G.b,gv.orchard,fun money hm => ?_⟩
  have dim : 0 < ((S₁).dim + (S₁).dim : ℕ) := add_pos pos pos
  have dr := Nat.cast_pos (α:=ℝ) |>.mpr dim
  obtain ⟨g,gp,tiny⟩ := exists_rat_btwn (div_pos hm dr)
  obtain ⟨J,C,_,_,_,_,_,_,M,d,r,k,clear⟩ :=
    val.records speed ord span gap ca cj χ sail gv.works dim gv.rank gv.pos gp
      (Till.Cash.cast _) kp
  refine ⟨I,J,C,lin,fin,ne,_,_,inferInstance,_,_,_,_,M,g,G.c,
    ⟨clear,d,d.symm ▸ ((lt_div_iff₀' dr).mp tiny).le,gv.stiff,gv.planted,?_⟩,r,k⟩
  intro u on_
  obtain ⟨_,air⟩ := on_.plays
  exact BanquetLaw.cook _ _ sail yacht _ _ val.valid U.fees
    (by rw [clear.simp_]; exact val.bill speed) _ gv.works air.ready.clean

end OAI.NumberTheory.Langlands.LatticeModifications.Link
