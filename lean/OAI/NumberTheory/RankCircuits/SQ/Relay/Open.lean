/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Relay.Ridge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} (q : Sweep k I)


namespace SumPlus

variable {J K : Type*} [Field K] [LinearOrder K]

@[implicit_reducible] def cone {P : K → K → Prop} (h : ConeRel P) (s : Finset J) : Ascend s.sum P where
  Along p := ∀ i ∈ s, p i
  surely f i _ := f i
  lift _ {_ _} _ _ e := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact h.zero
    | @insert i s n ih =>
      rw [Finset.sum_insert n,Finset.sum_insert n]
      apply h.add (e i (Finset.mem_insert_self ..))
      apply ih trivial trivial
      exact fun j m => e j (Finset.mem_insert_of_mem m)

variable [IsStrictOrderedRing K] (s : Finset J) (k : K)
scoped instance : Ascend s.sum (PlusBound k) := cone (PlusBound.cone k) s
scoped instance : Ascend s.sum (TotLittle k) := cone (TotLittle.cone k) s

end SumPlus

def activation (i) := 2 * q.alpha i * q.radius i
def rate (i j) := q.alpha i * q.alpha j * (q.s i).mu * (q.s j).nu

theorem active_ok (i) : UnitOf k (q.p i) (q.activation i) := q.p_ok i
theorem rate_ok (i j) : UnitOf k (q.joint i j) (q.rate i j) := q.joint_ok i j

def stipend (i) :=
  q.activation i * (2 * k.tax (q.s i) + 3 * q.kappa * q.A * (q.s i).mu)

theorem slack_eq : q.slack =ₐ[z.G.v] ∑ i, q.stipend i := by
  rw [slack,val_sum]
  focus_sum; intro i
  unfold stipend
  xrtrop only [q.active_ok i,q.j_ok i,q.κ_ok,q.span_ok,q.μ_ok i]

theorem cap_eq :
    q.cap =ₐ[z.G.v] 2*q.kappa*q.A + 3/2 * ∑ i, q.activation i * (q.s i).nu := by
  have e : q.H =ₐ[z.G.v] (∑ i, q.activation i * (q.s i).nu) / 2 := by
    rw [H_sum,Scale.R.val_div,val_sum]
    focus_sum; intro i
    xrtrop only [q.active_ok i,q.ν_ok i]
  rw [div_mul_eq_mul_div,mul_div_assoc]
  unfold cap
  xrtrop only [q.κ_ok,q.span_ok,e]

/-- Huber weighted term. -/
def costTerm (i) (Y T : q.Card i) :=
  q.alpha i * (q.s i).nu * (huber (q.web i Y) (q.web i T) (q.r i)).val

theorem fullTerm (i) {Y T} (y : Y.box q.stop) (t : T.box (q.wall i)) (w : q.Whole i) :
    q.costTerm i Y T =
    q.alpha i * (q.s i).nu * ((q.web i Y).nd (q.web i T)).val ^ 2 / 2 := by
  have small : z.G.res q.stop + z.G.res (q.wall i) ≤ q.r i := by
    unfold Whole at w
    xrtrop only [w,q.r_ok i,q.stop_ok,q.wall_ok i]
  rw [costTerm, huber_eq
      (show (q.web i Y).box _ from y.map _) (show (q.web i T).box _ from t.map _)
      (by xtrop only [q.stop_ok]) (by xtrop only [q.wall_ok i]) small,
    Scale.R.val_div,Scale.R.val_pow,Scale.R.val_ofNat,mul_div_assoc]

def totalCost (T : q.Cards) (P : k.space.Flag) (Y : q.Cards) :=
  (k.height P).val + q.kappa * P.nnorm.val ^ 2 / 2 + ∑ i, q.costTerm i (Y i) (T i)

theorem objective_eq (T P Y) :
    q.objective T P Y =ₐ[z.G.v] q.totalCost T P Y := by
  rw [objective,base,totalCost,Scale.R.val_add,val_sum]
  apply AlmostEq.add
  · xrtrop only [q.κ_ok]
  focus_sum; intro i
  unfold costTerm
  xrtrop only [q.α_ok i,q.ν_ok i]

variable [Soundness] {q}

namespace Run

variable (u : q.Run) (d : I → q.game.D)

theorem wins [Tight] (pd : u.Paid) {P Y} (comp : q.Team P Y)
    (x : z.G.R) (lo : 0 ≤ x) (hi : x ≤ 1) :
    q.totalCost u.x.T u.Z (u.roster d) +
      q.kappa * x.val * (P.nowe u.Z (-x)).val ≤ₐ[k.g.v] q.totalCost u.x.T P Y := by
  have e :
      (q.κ * x * P.nowe u.Z (-x)).val =ₐ[z.G.v]
      q.kappa * x.val * (P.nowe u.Z (-x)).val := by xrtrop only [q.κ_ok]
  xrtrop only [e,u.optimal pd (show q.Team u.Z (u.roster d) from u.team pd d) comp x lo hi,
    q.objective_eq u.x.T u.Z (u.roster d),q.objective_eq u.x.T P Y,q.κ_ok]

/-- Weighted pair trace. -/
def twine (i j) :=
  q.rate i j *
  (q.radius i * q.radius j + (u.vertical i (d i)).val * q.radius j +
    q.radius i * (u.horizontal j (d j)).val)

theorem twine_eq (i j) :
    (q.joint i j * u.pair d i j).val =ₐ[z.G.v] u.twine d i j := by
  unfold twine pair
  xrtrop only [q.rate_ok i j,q.r_ok i,q.r_ok j]

theorem twine_bound (i j) :
    u.twine d i j ≼₊ q.activation i * (q.s i).mu * (q.activation j * (q.s j).nu) := by
  unfold twine rate activation
  xrtrop only [u.vert_bound i (d i),u.hor_bound j (d j),q.r_ok i,q.r_ok j,
    q.speed_ok i,q.speed_ok j]

def spend :=
  q.kappa * (k.deficit u.Z).val +
  ∑ i, q.alpha i * (u.expense i (d i)).val

theorem spend_eq :
    (q.κ * k.deficit u.Z + ∑ i, q.α i * u.expense i (d i)).val =ₐ[z.G.v] u.spend d := by
  rw [Scale.R.val_add,val_sum,spend]
  apply AlmostEq.add
  · xrtrop only [q.κ_ok]
  focus_sum; intro i
  xrtrop only [q.α_ok i]

end Run

namespace Ridge

variable {H L : Type} [Fintype H] [Fintype L]
  (r : q.Ridge H L) (u : q.Run) (d : I → q.game.D)
  (P : H → L → z.G.R)

def purse := ∑ a, ∑ b, q.rate (r.hi a) (r.lo b) * (P a b).val

def winter := ∑ a, ∑ c, u.twine d (r.hi a) (r.hi c)
def summer := ∑ b, ∑ i, u.twine d (r.lo b) i

omit [Fintype L] in
private theorem winter_eq : r.north u d =ₐ[z.G.v] r.winter u d := by
  simp only [north,winter,val_sum]
  focus_sum; intro a; focus_sum; intro c
  exact u.twine_eq d _ _

omit [Fintype H] in
private theorem summer_eq : r.south u d =ₐ[z.G.v] r.summer u d := by
  simp only [south,summer,val_sum]
  focus_sum; intro b; focus_sum; intro i
  exact u.twine_eq d _ _

omit [Soundness] in
private theorem purse_eq : r.win P =ₐ[z.G.v] r.purse P := by
  simp only [win,purse,val_sum]
  focus_sum; intro a; focus_sum; intro b
  xrtrop only [q.rate_ok (r.hi a) (r.lo b)]

theorem cashout [Tight] (pd : u.Paid) (sel : u.Select d)
    (stop : Finset HPrime) (good : ∀ p ∈ stop, p ∈ k.roof.pays ∧ p.num ≼ 1) :
    u.spend d + r.purse P + (r.stash u stop).val ≤ₐ[k.g.v]
      (∑ i, q.stipend i) + r.winter u d + r.summer u d + (r.loss u d P).val := by
  xrtrop only [r.euler u d P stop good pd sel,
    u.spend_eq d,r.purse_eq P,q.slack_eq,r.winter_eq u d,r.summer_eq u d]

open scoped SumPlus

omit [Fintype L] in
/-- Crude trace bounds. -/
theorem winter_bound :
    r.winter u d ≼₊
      (∑ a, q.activation (r.hi a) * (q.s (r.hi a)).mu) *
      (∑ a, q.activation (r.hi a) * (q.s (r.hi a)).nu) := by
  unfold winter
  rw [Finset.sum_mul]
  focus_sum; intro a; focus_sum; intro c
  exact u.twine_bound ..

omit [Fintype H] in
theorem summer_bound :
    r.summer u d ≼₊
      (∑ b, q.activation (r.lo b) * (q.s (r.lo b)).mu) *
      (∑ i, q.activation i * (q.s i).nu) := by
  unfold summer
  rw [Finset.sum_mul]
  focus_sum; intro b; focus_sum; intro i
  exact u.twine_bound ..

end Ridge

namespace Run

variable (u : q.Run) (d : I → q.game.D) [Tight] (pd : u.Paid)
  {i j : I} (l : q.Link i j)
include pd l

theorem high_short (t : q.Tall i j) :
    (u.shortage d i j (u.highPrize d i j)).val ≼₊ q.rate i j * q.err i j * q.A ^ 2 := by
  xrtrop only [u.high_gain d l pd t,q.rate_ok i j,l.tolerance_ok,q.A₀_ok]

theorem low_short (w : q.Whole j) (t : q.Tall j i) :
    (u.shortage d i j (u.lowPrize d i j)).val ≼₊ q.rate i j * q.err i j * q.A ^ 2 := by
  xrtrop only [u.low_gain d l pd w t,q.rate_ok i j,l.tolerance_ok,q.A₀_ok]

end Run

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep
