module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Ensemble
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Launch
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Stage
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Festival

/-! # Paying for compatible operations on year nodes -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory Mint Ordnance

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {σ : Type} [Finite σ] {d : Dial S σ}

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
variable [ReelBase R]
  {a : ℕ} {i : R.I} {j l : ℕ} {ι : Type}

namespace WT.Ensemble

open Filter Lamp Lab Setting

/-- Pull-coherent family over standard years. -/
def Harmonic (α : ∀ q : Years S a l, (q.2.1.node i Unit).E) :=
  ∀ ⦃q q'⦄ (h : q ≤ q'), ((reelAt S i a l).step h).pull (α q) = α q'

variable {α β γ : ∀ q : Years S a A.floor, (q.2.1.node i Unit).E}

/-- Using the same term by term weight-reading rule as for plans. -/
def Used (d : Dial S σ) (j : ℕ)
    (α : ∀ q : Years S a A.floor, (q.2.1.node i Unit).E) (w : A.Offer σ) :=
  ∃ q c, ∃ r : (daily A d i q).Recipe j (α q) c, r.offer = w

lemma getPaid [CarryAPI R.toGround] {q : Years S a A.floor} {c : (daily A d i q).cells}
    {η} (r : (daily A d i q).Recipe j η c)
    [Subsingleton R.I] [HomeAPI R] (b : A.WTReady) (hd : d.Valid) (g : (A.alcove d).Scaffold)
    (m : A.D.plaques.simple → (A.alcove d).Prices)
    (hp : r.offer.Valid (A.alcove d)) (e : AfterFine A.D r.offer.CanTest)
    (h : ∀ w, m w = r.offer.fare (A.alcove d) w) :
    Paid r m := by
  refine ⟨hp, e, h, Offer.exists_menu e, fun n => n.serves hp g,
    ?_, hp.rate g e r.issued, r.activated b.body hd, ?_⟩
  case refine_2 =>
    intro V W t δ y le dye
    let k := keystone_anti R le.1
    have ok {s} (e : s ≤ q) :
        (Dye.one δ (Plaques.flood (R.keystone s.1.t) W)).Ok (R.keystone s.1.t) (R.border a) :=
      let u := daily_valid (i := i) b hd s
      Dye.ok_one _ (t.2.pay u.patrol u.co (t.1.trans (keystone_anti R e.1)))
    refine ⟨ok le, GlowAPI.shines _ _ (ok le).clear,
      down_reads _ _ le _ (ok le).clear (ok le_rfl).clear ?_⟩
    simpa only [add_zero] using! reads_flood δ 0 k W
  intro P K v n f k rep
  rw [h, n.printed_germ hp g e] at rep
  filter_upwards [(ChartBook.in_season _).mp (Germ.coe_eq.mp rep.symm)] with Z t
  intro z u M
  exact (t _ _).trans (n.see hp u M f)

variable [CarryAPI R.toGround] [Subsingleton R.I] [HomeAPI R]
  {u v w : A.Offer σ} (a0 : A.WTReady) (hd : d.Valid)
include a0 hd

lemma import_year (h : Harmonic α) (m : Used d j α u) :
    ∀ᶠ q : Years S a A.floor in atTop,
      (daily A d i q).Imports j (α q) (.refl ..) id 0 u := by
  obtain ⟨r,_,s,rfl⟩ := m
  filter_upwards [eventually_ge_atTop r] with q rq
  exact (Post.Ships.regular A
    (down_ships a0.body hd hd (takes_itself d) q.2.2 rq (h rq))
    (daily_valid a0 hd r) (daily_valid a0 hd q)
    (keystone_anti R rq.1)).imports s

variable [ReelWarm R] [MarketAPI.{1} R] [CrownAPI S]

lemma occurs (h : Harmonic α) (j : ℕ) :
    ∃ u, Used d j α u := by
  obtain ⟨l,bl,hi⟩ := (S.eventually_bright.and (eventually_ge_atTop A.floor)).exists
  obtain ⟨w,g,v⟩ := HomeAPI.city a0.body hd i a hi bl Unit
  have m := City.market (homeCity A d i a l Unit) (ReelWarm.shape i a bl Unit)
  obtain ⟨y⟩ := (inferInstance : Nonempty (Years S a l))
  obtain ⟨q,-,c,t,k⟩ := m.issue g j (fun q => α (actual hi q)) (fun p q e => by
    rw [← Node.Map.Strict.pull_eq]
    exact @h (actual hi p) (actual hi q) e) y
  exact ⟨_, actual hi q, c, ⟨(v.post q).healthy c,t,k⟩, rfl⟩

variable [R.Valid]

lemma mix (x : Used d j α u) (y : Used d j β v) (z : Used d j γ w)
    (a : Harmonic α) (b : Harmonic β) (c : Harmonic γ)
    (t : ℚ) (h : ∀ q, α q = β q + t • γ q) :
    AfterFine A.D fun V c =>
      u.CanTest V c ∧ v.CanTest V c ∧ w.CanTest V c ∧
      ∀ δ, Leaf.Mix (A.alcove d) (u.test δ c) (v.test δ c) t (w.test δ c) := by
  obtain ⟨q,ix,iy,iz⟩ := ((import_year a0 hd a x).and
    ((import_year a0 hd b y).and (import_year a0 hd c z))).exists
  exact (home_mixes a0 hd q.2.2 t (by rw [h,map_add,map_smul])).mixed
    (daily_valid a0 hd q) a0.portrait ix iy iz

lemma fine (x : Used d j α u) (a : Harmonic α) :
    AfterFine A.D u.CanTest := by
  have t := mix a0 hd x x x a a a 0 (by simp)
  exact ⟨t.valid,t.portrait,t.event.mono fun _ i => i.1⟩

variable [ReelLegend R] [ReelLegible R]

lemma valid (x : Used d j α u) : u.Valid (A.alcove d) := by
  obtain ⟨q,_,r,rfl⟩ := x
  -- charge_valid argument; operation doesn't have to be monomial.
  have sm (c : Bool → Option Unit) := fold_ships (j := j) a0.body hd q.2.2 (α q) c
  refine Post.issues_valid a0.portrait (daily_valid a0 hd q)
    (HomeAPI.post a0.body hd q.2.1 q.2.2 i Bool).soon
    rfl rfl (sm Dye.all) (sm _) (sm _) ?_ r
  have ee := q.2.1.recolor_mix i (c := Dye.all) (d := Dye.side false)
    (e := Dye.side true) rfl rfl rfl rfl (α q)
  rw [← Rat.cast_one (α := ℂ)]
  exact home_mixes a0 hd q.2.2 1 (by rw [ee,map_add,one_smul])

variable (g : (A.alcove d).Scaffold)
include g

lemma fare_add (x : Used d j α u) (y : Used d j β v) (z : Used d j γ w)
    (a : Harmonic α) (b : Harmonic β) (c : Harmonic γ)
    (h : ∀ q, α q = β q + γ q) :
    u.fare (A.alcove d) = v.fare (A.alcove d) + w.fare (A.alcove d) := by
  -- As for Chamber.fare_relation.
  have X := valid a0 hd x
  have Y := valid a0 hd y
  have Z := valid a0 hd z
  apply (mix a0 hd x y z a b c 1 (fun q => by rw [h,one_smul])).step_ext
  rintro V co p ⟨uc,vc,wc,m⟩ hs
  let s := u.sectors ∪ v.sectors ∪ w.sectors
  rw [LinearMap.add_apply,
    X.fare_bit (fine a0 hd x a) g co uc (s := s)
      (Finset.subset_union_left.trans Finset.subset_union_left),
    Y.fare_bit (fine a0 hd y b) g co vc (s := s)
      (Finset.subset_union_right.trans Finset.subset_union_left),
    Z.fare_bit (fine a0 hd z c) g co wc (s := s) Finset.subset_union_right,
    ← smul_add, ← Finset.sum_add_distrib]
  exact congrArg (_ • ·) (Finset.sum_congr rfl fun δ _ => by
    simpa only [Rat.cast_one, one_smul] using
      (m δ).ask g (X.test_unique uc _) (Y.test_unique vc _) (Z.test_unique wc _))

end WT.Ensemble
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory Mint Ordnance

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {σ : Type} [Finite σ] {d : Dial S σ}

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
variable [ReelBase R]
  {a : ℕ} {i : R.I} {j l : ℕ} {ι : Type}

namespace WT.Ensemble

open Filter Lamp Lab Setting

variable [ReelLegend R] [ReelLegible R]

omit [ChowCharge R.k] in
lemma harmonic (e : (S.profile i).Aux → ℕ) (x : Input S i a) :
    Harmonic (l:=l) (fun q => q.2.1.legend i e x) :=
  fun q r h => q.2.1.legend_step r.2.1 h i e x

omit [ChowCharge R.k] in
lemma sum_harmonic (e : ι → (S.profile i).Aux → ℕ) (x : ι → Input S i a) (B : Finset ι) :
    Harmonic (l:=l) (combined e x B) := by
  intro q r h
  rw [combined,combined,map_sum]
  exact Finset.sum_congr rfl fun _ _ => harmonic _ _ h

variable [CarryAPI R.toGround] [Subsingleton R.I] [HomeAPI R]
  [ReelWarm R] [MarketAPI.{1} R] [CrownAPI S] [R.Valid]
  [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
  [ChowPointAPI R.k] [ProperCancel (Space R.k)]

lemma agreement (a0 : A.WTReady) (hd : d.Valid) (ht : (charged R).Good A)
    (g : (A.alcove d).Scaffold)
    (e : ι → (S.profile i).Aux → ℕ) (x : ι → Input S i a) (B : Finset ι)
    {u : A.Offer σ} (p : Used d j (combined e x B) u) (w) :
    amount A d j e x B w = u.fare (A.alcove d) w := by
  classical
  induction B using Finset.induction_on generalizing u with
  | empty =>
    have t := sum_harmonic (l:=A.floor) e x ∅
    have r := left_eq_add.mp (fare_add a0 hd g p p p t t t (by simp [combined]))
    rw [amount, Finset.sum_empty,r]
    rfl
  | @insert b B hb ih =>
    have t := sum_harmonic (l:=A.floor) e x B
    have s := harmonic (l:=A.floor) (e b) (x b)
    obtain ⟨v,hv⟩ := occurs a0 hd s j
    obtain ⟨z,hz⟩ := occurs a0 hd t j
    rw [fare_add a0 hd g p hv hz (sum_harmonic ..) s t
      (by intro q; rw [combined,Finset.sum_insert hb,combined]),
      LinearMap.add_apply, ← ih hz, amount, Finset.sum_insert hb, measure,
      (ht.room d hd i j (e b)).tallies g _ hv]
    rfl

omit [ProperCancel (Space R.k)] in
theorem measures [OrderAPI.{1} R] [WK.StackAPI R.k]
    [BMLaws (Space R.k)] [CycleAPI R.k] [ChargeAPI R.k]
    (t : Launch R) (r : Roomy A) (p : A.D.Portrait) (hd : d.Valid)
    (j : ℕ) (e : ι → (S.profile i).Aux → ℕ) (x : ι → Input S i a) (B : Finset ι) :
    Measures A d j e x B := by
  have := t.plateau
  have a0 := r.ready p
  have g := scaffold r.body r.armed hd
  have m := sum_harmonic (l:=A.floor) e x B
  constructor
  · exact ((eventually_ge_atTop A.floor).and S.eventually_bright).exists
  · obtain ⟨_,q,c,z,_⟩ := occurs a0 hd m j
    exact ⟨q,c,⟨z⟩⟩
  · intro q c z
    have u : Used d j (combined e x B) z.offer := ⟨q,c,z,rfl⟩
    exact getPaid z a0 hd g _ (valid a0 hd u) (fine a0 hd u m)
      (agreement a0 hd (t.sound a0) g _ _ _ u)
  · intro l hi bl q X u y eq
    obtain ⟨w,g,v⟩ := HomeAPI.city a0.body hd i a hi bl Unit
    let C := homeCity A d i a l Unit
    obtain ⟨o,t⟩ := g q
    obtain ⟨⟨q',c⟩,f,s,k,b⟩ := City.margin (i := (⟨q,o⟩ : C.Site)) u t y j
    let n : q ≤ q' := f.le
    let a' : (q'.2.1.node i Unit).Map (q.2.1.node i Unit) := (reelAt S i a l).step n
    refine ⟨q', n, c, ⟨(v.post q').healthy c,s,k,(a'.trans u).kPull y,b.of_backedBy,?_⟩, b⟩
    change EO.part j (EO.charge ((a'.trans u).kPull y)) = EO.part j (combined e x B q')
    rw [← Node.Map.pull_charge,Node.Map.pull_trans, ← Node.Map.pull_part,eq,
      Node.Map.pull_part]
    exact congrArg _ (sum_harmonic _ _ _ n)

end WT.Ensemble
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
