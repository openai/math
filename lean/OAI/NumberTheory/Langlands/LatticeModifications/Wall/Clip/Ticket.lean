module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Book
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Center
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Join

/-!
Pricing by clipping a stock. This file handles all properties of Trade
except funding. Includes read, union (fee apart on support), portability
and cash (without `Season` assumptions).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip

/-!
Clipping a through stock by staged activation on rig refinements.
-/

section

open AG
variable {R : Roster} {S : Shape R} {A : Ordnance S} {X Y : A.Rig}
  {j : S.Panel} {Z : Space (WittVector R.p R.k)}
  {u : EStamp X.farm.gd}

section
variable {L : Space R.k} {G : GD L} {t : Parameter G}
  {u v d : EStamp G} {T : Trait S} {I : QIdeal Z}
  {w : Through T j t u Z} {z : Through T j t v Z}

lemma Cut.switch (cut : Cut w I d) (e : u.ideal = v.ideal) (h : w.Agrees z) :
    Cut z I d where
  le := e.ge.trans cut.le
  image p reg ha := by
    rw [← h (p.mono e.le) p]
    exact cut.image _ reg ha

end

lemma arena [LandAPI S] (b : A.Body) (X : A.Rig) : Arena X.farm.param :=
  Arena.of_good X.nice.charted
    ((LandAPI.fresh X.M.act).arr X.nice.charted).1 (b.day X.cell).good

def Ladders (A : Ordnance S) : Prop :=
  ∀ (X : A.Rig) (J : QIdeal X.farm.space), J.FG → X.farm.gd.KeepsIdeal J →
    (∀ ⦃B⦄ (x : X.farm.space B), X.farm.param.val x ∈ J.val x) →
      ∃ Y : A.Rig, ∃ a : X.Arrow Y, ∃ s : EStamp Y.farm.gd,
        s.ideal = J.pull a.farmMap.map

variable [ChartedAPI R.k] [LandAPI S]
  {w : Through A.T j X.farm.param u Z}
  {d : EStamp X.farm.gd}
  {n i : ℕ}
  {I : QIdeal Z}

lemma Level.activate (l : Level w I d i) (c : Cap X.farm.param u n)
    (b : A.Body) (climb : Ladders A) (hi : I.FG) :
    ∃ Y : A.Rig, ∃ a : X.Arrow Y, ∃ d', Cut (w.up a) I d' := by
  induction i generalizing X with
  | zero =>
    let a := Ordnance.Rig.Arrow.refl X
    exact ⟨X,a,_,l.cut.pull a.farmMap.gdMap (along a)⟩
  | succ i ih =>
    have h := (arena b X).toHall
    obtain ⟨J,q⟩ := l.center h c
    obtain ⟨Y,a,s,hs⟩ := climb X J (q.fg l h c hi) (q.invariant (arena b X))
      (fun _ => q.contains h)
    have m : Level (w.up a) I ((d.pull a.farmMap.gdMap).mul s) i :=
      (l.pull a.farmMap.gdMap (along a)).step (arena b Y).toHall
        (hs.symm ▸ q.pull _ (along a))
    obtain ⟨V,r,d',k⟩ := ih m (c.pull _ (along a))
    refine ⟨V,a.trans r,d',k.switch ?_ ?_⟩
    · rewrite [EStamp.pull_ideal, EStamp.pull_ideal, EStamp.pull_ideal]
      exact (QIdeal.pull_comp _ _ _).symm
    · intro _ _ _ _ _ _ _
      unfold Through.up
      rw [Through.point_pull, Through.point_pull, Through.point_pull]
      rfl

lemma activate (w : Through A.T j X.farm.param u Z) (c : Cap X.farm.param u n)
    (b : A.Body) (climb : Ladders A) (hi : I.FG) :
    ∃ Y : A.Rig, ∃ a : X.Arrow Y, ∃ d', Cut (w.up a) I d' := by
  have l : Level w I (ceiling X.farm.param 0) n := Level.start c (by
    intro B x
    rw [Equation, ceiling_ideal, pow_zero])
  exact l.activate c b climb hi

end

/-!
The bare coupons with geometry; actually bounded by n. A season
is where pricing compatibility holds. In-season, agreements and
operations on parcels.
-/

section

open AG
variable {R : Roster} {S : Shape R} {Z : Space (WittVector R.p R.k)}
  {Seal : Setting R → Type} {j : S.Panel}

structure Parcel (b : Book Z j Seal) (A : Ordnance S) (c : Seal A.D)
    (n : ℕ+) (U : Set A.D.Stone) (X : A.Rig) where
  u : EStamp X.farm.gd
  w : Through A.T j X.farm.param u Z
  stock : b.Stock A c n U X u w
  cap : Cap X.farm.param u n

structure Season (b : Book Z j Seal) (bare : Brocade S)
    (A : Ordnance S) (c : Seal A.D) (c₀ : bare.Seal A.D)
    (n : ℕ+) (L : Panels S Z) : Prop where
  body : A.Body
  trade : bare.Trade A c₀ n
  assets : b.Assets bare A c c₀ n L

section Helpers
variable {O : Layer S} {M : Farm O} {D : ℕ} (h : M.Day D)

lemma touch_le {e f : VDivR M.param} (he : (e-f).Eff) (t : M.param.Touch) :
    t.eval f ≤ t.eval e := by
  have := t.eval_nonneg he.effective
  rwa [map_sub, sub_nonneg] at this

include h

lemma supp_mono {e f : VDivR M.param} (he : e.Eff) (hf : (f-e).Eff) :
    M.supp e ⊆ M.supp f :=
  (h.supp_subset_iff he (sub_add_cancel f e ▸ hf.add he)).mpr
    fun _ ha => ha.trans_le (touch_le hf _)

lemma agree_fee {e f : VDivR M.param} (he : (e-f).Eff) (hf : (f-e).Eff) : e = f := by
  apply h.rows.some.ext h.good
  intro i
  exact (touch_le hf _).antisymm (touch_le he _)

lemma agree_ideal {u v : EStamp M.gd} (p : u.Vertical M.param) (q : v.Vertical M.param)
    (eq : p.imprint = q.imprint) : u.ideal = v.ideal :=
  le_antisymm
    ((h.balance p q).mp (by rw [eq, sub_self]; exact VDivR.eff_zero))
    ((h.balance q p).mp (by rw [eq, sub_self]; exact VDivR.eff_zero))

end Helpers

variable {b : Book Z j Seal} {bare : Brocade S} {L : Panels S Z}
  {A : Ordnance S} {c : Seal A.D} {c₀ : bare.Seal A.D} {n : ℕ+}
  {U V : Set A.D.Stone} {X Y : A.Rig} {I : QIdeal Z}

namespace Parcel
variable (p : Parcel b A c n U X)

lemma vertical : p.u.Vertical X.farm.param := p.cap.vertical

def fee : VDivR X.farm.param := p.vertical.imprint

lemma eff : p.fee.Eff := p.vertical.imprint_eff

def relabel {E : Setting R} {v : E.View A.D} {c' : Seal E}
    (h : b.Portable A v c c' n U) :
    Parcel b (A.retitle E) c' n (v.project ⁻¹' U) (X.relabel v) :=
  ⟨p.u,p.w,h p.stock,p.cap⟩

end Parcel

namespace Season
variable (s : Season b bare A c c₀ n L)
include s

lemma day (X : A.Rig) : X.farm.Day S.dim := s.body.day X.cell

lemma priced (p : Parcel b A c n U X) : bare.Prices c₀ n U X p.fee :=
  (s.assets.priced p.stock).choose_spec

def parcel {u w} (p : b.Stock A c n U X u w) : Parcel b A c n U X where
  u := u
  w := w
  stock := p
  cap := by
    obtain ⟨v,hv⟩ := s.assets.priced p
    exact ((s.day X).cap_iff v n).mpr (s.trade.below hv)

lemma issue (h : A.D.Coin U) : ∃ X, Nonempty (Parcel b A c n U X) := by
  obtain ⟨X,_,_,p⟩ := s.assets.issue h
  exact ⟨_,⟨s.parcel p⟩⟩

lemma up (a : X.Arrow Y) (p : Parcel b A c n U X) :
    ∃ q : Parcel b A c n U Y,
      (p.u.pull a.farmMap.gdMap).ideal = q.u.ideal ∧ (p.w.up a).Agrees q.w := by
  obtain ⟨v,z,h,g⟩ := s.assets.up a p.stock
  let q := s.parcel h
  have e := s.trade.unique (s.trade.up a (s.priced p)) (s.priced q)
  have eq := agree_ideal (s.day Y) _ q.vertical
    ((p.vertical.imprint_pull _ a.farmMap.away).trans e)
  exact ⟨q,eq,g eq⟩

variable (p : Parcel b A c n U X) (q : Parcel b A c n V X)

lemma mono (h : U ⊆ V) : q.u.ideal ≤ p.u.ideal :=
  ((s.day X).balance q.vertical p.vertical).mp
    (s.trade.mono (s.priced p) (s.priced q) h)

lemma agree (h : U ⊆ V) : p.w.Agrees q.w :=
  s.assets.agree p.stock q.stock h (s.mono p q h)

lemma apart (h : Disjoint U V) :
    Disjoint (X.farm.supp p.fee) (X.farm.supp q.fee) :=
  s.trade.apart (s.priced p) (s.priced q) h

lemma apart_total (h : Disjoint U V) : Disjoint p.u.supp q.u.supp := by
  apply (s.day X).unpeel_disjoint p.vertical
  rw [← (s.day X).supp_imprint p.vertical, ← (s.day X).supp_imprint q.vertical]
  exact s.apart p q h

lemma union (h : Disjoint U V) :
    ∃ r : Parcel b A c n (U ∪ V) X, (p.u.mul q.u).ideal = r.u.ideal := by
  obtain ⟨_,_,m⟩ := s.assets.union p.stock q.stock h
  let r := s.parcel m
  exact ⟨r, agree_ideal (s.day X) _ r.vertical
    ((p.vertical.imprint_mul q.vertical).trans
      (s.trade.unique (s.trade.union (s.priced p) (s.priced q) h) (s.priced r)))⟩

end Season
end

/-!
Packages representing quotes for marked coupons, and their pricing law.
-/

section

open AG
variable {R : Roster} {S : Shape R} {Z : Space (WittVector R.p R.k)}
  {Seal : Setting R → Type} {j : S.Panel}

structure Ticket (b : Book Z j Seal) (I : QIdeal Z)
    (A : Ordnance S) (c : Seal A.D) (n : ℕ+) (U : Set A.D.Stone) (X : A.Rig) where
  parcel : Parcel b A c n U X
  d : EStamp X.farm.gd
  cut : Cut parcel.w I d

variable {b : Book Z j Seal} {bare : Brocade S} {L : Panels S Z}
  {A : Ordnance S} {c : Seal A.D} {c₀ : bare.Seal A.D} {n : ℕ+}
  {U V : Set A.D.Stone} {X Y : A.Rig} {I : QIdeal Z}

namespace Ticket

variable (t : Ticket b I A c n U X)

lemma cap : Cap X.farm.param t.d n := t.parcel.cap.mono t.cut.le

lemma vertical : t.d.Vertical X.farm.param := t.cap.vertical

def fee : VDivR X.farm.param := t.vertical.imprint

lemma cash : RealCoeff.Rational t.fee := RealCoeff.rational_of _

lemma eff : t.fee.Eff := t.vertical.imprint_eff

lemma below (h : X.farm.Day S.dim) :
    ((n:ℕ) • VDivR.scalar _ - t.fee).Eff :=
  (h.cap_iff t.vertical n).mp t.cap

lemma residual (h : X.farm.Day S.dim) : (t.parcel.fee - t.fee).Eff :=
  (h.balance _ _).mpr t.cut.le

lemma sub (h : X.farm.Day S.dim) :
    X.farm.supp t.fee ⊆ X.farm.supp t.parcel.fee :=
  supp_mono h t.eff (t.residual h)

def relabel {E : Setting R} {v : E.View A.D} {c' : Seal E}
    (h : b.Portable A v c c' n U) :
    Ticket b I (A.retitle E) c' n (v.project ⁻¹' U) (X.relabel v) :=
  ⟨t.parcel.relabel h,t.d,t.cut⟩

lemma read (goal : Goal S Seal) (epoch : A.Epoch) (h : b.Honest A c n I goal)
    {F : FieldOver R.toGround} {C : Scene S F} {r} (act : A.Active C r)
    (σ : Tag R.p F.K) (hs : ∀ j, C.tag j = σ) (v : C.Strings) (l : A.D.Stone) :
    X.M.read X.r r v l t.fee = goal.toll c C σ hs U ((n:ℕ)*A.depth) v l := by
  obtain ⟨y,rfl⟩ := Scene.strings_surjective v
  have cal := epoch.cal act X
  obtain ⟨x,arr⟩ := (epoch.unique (by rw [act.depth]; exact A.positive) X y.pilot l).exists
  exact t.cut.read t.parcel.cap t.vertical cal y arr
    (h t.parcel.stock act σ hs y l x arr)

end Ticket

namespace Season
variable (s : Season b bare A c c₀ n L)
include s

lemma up_ticket (a : X.Arrow Y) (t : Ticket b I A c n U X) :
    ∃ t' : Ticket b I A c n U Y, t'.fee = a.transplant.fee t.fee := by
  obtain ⟨q,e,g⟩ := s.up a t.parcel
  exact ⟨⟨q,_,(t.cut.pull _ (along a)).switch e g⟩,
    t.vertical.imprint_pull a.farmMap.gdMap a.farmMap.away⟩

lemma empty_ticket (t : Ticket b I A c n ∅ X) : t.fee = 0 := by
  have := t.residual (s.day X)
  rw [s.trade.empty (s.priced t.parcel)] at this
  exact agree_fee (s.day X) (by rw [sub_zero]; exact t.eff) this

variable (t : Ticket b I A c n U X) (t' : Ticket b I A c n V X)

lemma apart_ticket (h : Disjoint U V) :
    Disjoint (X.farm.supp t.fee) (X.farm.supp t'.fee) :=
  (s.apart t.parcel t'.parcel h).mono (t.sub (s.day X)) (t'.sub (s.day X))

lemma union_ticket (h : Disjoint U V) :
    ∃ r : Ticket b I A c n (U ∪ V) X, r.fee = t.fee + t'.fee := by
  obtain ⟨r,e⟩ := s.union t.parcel t'.parcel h
  let z := r.w.restrict e.ge
  have hz : Cut z I (t.d.mul t'.d) :=
    t.cut.union t'.cut z
      (fun _ _ _ _ _ _ _ => (s.agree t.parcel r Set.subset_union_left).symm _ _)
      (fun _ _ _ _ _ _ _ => (s.agree t'.parcel r Set.subset_union_right).symm _ _)
      (s.apart_total _ _ h)
  exact ⟨⟨r,_,hz.switch e (r.w.agrees_restrict _).symm⟩,
    t.vertical.imprint_mul t'.vertical⟩

variable [ChartedAPI R.k] [LandAPI S]

lemma mono_ticket (h : U ⊆ V) : (t'.fee - t.fee).Eff :=
  ((s.day X).balance _ _).mpr
    (t'.cut.mono t.cut (arena s.body X).toHall t'.parcel.cap
      (s.mono _ _ h) (s.agree _ _ h).symm)

lemma unique_ticket (t' : Ticket b I A c n U X) : t.fee = t'.fee :=
  agree_fee (s.day X) (s.mono_ticket t' t le_rfl) (s.mono_ticket t t' le_rfl)

lemma issue_ticket (hi : I.FG) (climb : Ladders A) (h : A.D.Coin U) :
    ∃ X, Nonempty (Ticket b I A c n U X) := by
  obtain ⟨X,⟨p⟩⟩ := s.issue h
  obtain ⟨Y,a,d,k⟩ := activate p.w p.cap s.body climb hi
  obtain ⟨q,e,g⟩ := s.up a p
  exact ⟨Y,⟨⟨q,d,k.switch e g⟩⟩⟩

end Season

def offer (b : Book Z j Seal) (I : QIdeal Z) (κ : ℝ) : Quote S Seal where
  aperture := κ
  Prices {A} c n U X e := ∃ t : Ticket b I A c n U X, t.fee = e
  cash := by rintro _ _ _ _ _ _ ⟨t,rfl⟩; exact t.cash

lemma portable (I : QIdeal Z) (κ : ℝ) (goal : Goal S Seal) (form : Form S)
    {E : Setting R} {v : E.View A.D} {c' : Seal E}
    (h : b.Portable A v c c' n U) :
    ((offer b I κ).market goal form).Portable A v c c' n U := by
  rintro X _ ⟨t,rfl⟩
  exact ⟨t.relabel h,rfl⟩

def Funded (κ : ℝ) (t : Ticket b I A c n U X) :=
  X.farm.hrz S.principal - κ • X.farm.cl t.fee ∈ X.farm.special.gd.weak

lemma Season.deal [ChartedAPI R.k] [LandAPI S] (s : Season b bare A c c₀ n L)
    (epoch : A.Epoch) (climb : Ladders A) (hi : I.FG) (goal : Goal S Seal)
    (form : Form S) (h : b.Honest A c n I goal) {κ : ℝ} (hk : 0 < κ)
    (pay : ∀ ⦃U X⦄ (t : Ticket b I A c n U X), Funded κ t) :
    ((offer b I κ).market goal form).Trade A c n where
  pos := hk
  issue h := by
    obtain ⟨X,⟨t⟩⟩ := s.issue_ticket hi climb h
    exact ⟨X,t.fee,t,rfl⟩
  unique := by rintro _ _ _ _ ⟨t,rfl⟩ ⟨u,rfl⟩; exact s.unique_ticket t u
  up a := by rintro ⟨t,rfl⟩; exact s.up_ticket a t
  coin p := s.trade.coin (s.priced p.choose.parcel)
  eff := by rintro _ _ _ ⟨t,rfl⟩; exact t.eff
  below := by rintro _ _ _ ⟨t,rfl⟩; exact t.below (s.day _)
  empty := by rintro _ _ ⟨t,rfl⟩; exact s.empty_ticket t
  mono := by rintro _ _ _ _ _ ⟨t,rfl⟩ ⟨u,rfl⟩; exact s.mono_ticket t u
  apart := by rintro _ _ _ _ _ ⟨t,rfl⟩ ⟨u,rfl⟩; exact s.apart_ticket t u
  union := by rintro _ _ _ _ _ ⟨t,rfl⟩ ⟨u,rfl⟩; exact s.union_ticket t u
  fund := by rintro _ _ _ ⟨t,rfl⟩; exact pay t
  read := by rintro _ _ _ _ _ _ ⟨t,rfl⟩; exact t.read goal epoch h

end

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip
