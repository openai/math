module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Recital
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Coin
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Residents
public import OAI.NumberTheory.Langlands.LatticeModifications.Stand.BoxShape

/-!
# A joint dispatch supplies a libretto

Before choosing slope j, budget for a small quantity of bad area; this
will be used for rescue (uniform lag despite neglecting these bills).
Dispatch uses the common sale for the requested stickers, at slight
excess. In each dispatch keep only pure bills (prime and homogeneous
sticker prices) with at least one obligation (an activated price);
these get invoiced as a joint site.
-/

@[expose] public section

noncomputable section

/-!
## Sell a sheltered dispatch

Besides regular terms of sale, produce only stands fitting the tent at
a fixed season. This needs a team, not just sellability: fix finite team
before choosing slope, choose season by the feet, and subdivide label patches
according to this season.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign
open Filter Set Sampling Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {B : Type} [Fintype B] [DecidableEq B]
  {I : Type*} {U : UFrame I}
  {Q : Shape (l.roster B)} {C : Scene Q l.field}

variable {r : Station I l y}
  {Z : Finset ℕ} {w : Watcher r.v Q} (hv : w.view.Views Z)
  {N : Layout l y Z}
  {D : Type} {L : Landing l B D}

open _root_.Topology MGL
variable (w)
  (act : N.Active r.v0.tariff U r.v)
  (tent : BoxTent S) (cap : ℕ → ℝ)

lemma Watcher.permit (b : Bill C.Strings D (Poster l B))
    (act : N.Active r.v0.tariff U r.v) {n : ℕ} (holds : Holds n b.x)
    (thin : b.foot.Thin ((fun k : Z => tent.Ω (y k) (cap k) n) ∘ hv.index)) :
    tent.Permit U r.v0.tariff cap (fun _ => n) (w.stand hv N b) := by
  refine ⟨w.good hv act b, fun k => ?_⟩
  obtain ⟨_,mask,root⟩ := act.faint hv w.sees (w.launch b.x) b.foot
    (.of_forall fun _ => w.launch_holds _ _ holds) thin k
  exact ⟨_,root,mask⟩

variable {J : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
  {G : Plaques J D}

lemma season (team : PatrolTeam G C.Strings) :
    ∃ n, ∀ y ∈ team.feet, ∀ x ∈ C.ball y team.depth, Holds n x := by
  obtain ⟨n,b⟩ := (eventually_all.mpr fun y : team.feet => Watcher.holds_often y.1).exists
  exact ⟨n,fun y hy _ hx =>
    (Watcher.holds_cross team.pos (Scene.Near.crossNear hx)).mp (b ⟨y,hy⟩)⟩

variable [SMul J C.Strings]
include act

lemma sheltered {T : Booth G C.Strings} {V wt} {ω budget μ ε bad : ℝ}
    (tame : L.Tame wt) (sale : T.OpenForSale V wt Q.dim ω)
    (ball : T.ball = C.ball) (one : ∀ x : C.Strings, (1 : J) • x = x)
    (room : ω < budget) (mp : 0 < μ) (ep : 0 < ε) (bp : 0 < bad)
    {test : C.Strings → Finset (Set D)} (large : ∀ x, ∀ s ∈ test x, s ∈ G.large) :
    ∃ n, ∀ᶠ j in 𝓝[>] (0 : ℝ), ∃ c d M,
      (L.port T V).Cleared μ μ c d j M ∧
      d ≤ j⁻¹ * ε ∧ 1 ≤ j⁻¹ * ε ∧
      Budget (fun i => (M i).foot.area) (budget / j ^ Q.dim) ∧
      Exceptions (fun i => (M i).foot.area)
        (fun i => L.Pure (test (M i).x) (M i).toPacket) bad ∧
      ∀ i, tent.Permit U r.v0.tariff cap (fun _ => n) (w.stand hv N (M i)) := by
  obtain ⟨e,pe,cheap⟩ : ∃ e > 0, (1+e)*ω < budget :=
    Eventually.exists (f := 𝓝[>] (0 : ℝ)) (Eventually.and self_mem_nhdsWithin
      (((continuous_const.add continuous_id').mul continuous_const).continuousWithinAt.eventually
        (gt_mem_nhds (by simpa))))
  obtain ⟨c,d,low,lt,vc,vd,team,ev⟩ := sale μ mp e pe μ⁻¹
  obtain ⟨n,feet⟩ := season team
  have canvas := tame.canvas T c
    (fun _ => (fun k : Z => tent.Ω (y k) (cap k) n) ∘ hv.index)
    (fun _ _ _ => tent.hood ..) test large
  use n
  have high := tendsto_inv_nhdsGT_zero.atTop_mul_const ep
  filter_upwards [self_mem_nhdsWithin, ev, high.eventually (eventually_ge_atTop d),
    high.eventually (eventually_ge_atTop 1)] with j jp sold hd h1
  obtain ⟨_,fit,price,served⟩ := sold
  rw [ball] at fit
  obtain ⟨M,h,fromFoot⟩ := dispatch_patrol one canvas served jp (price.trans_lt cheap) bp
  refine ⟨c,d,M, ⟨mp,le_rfl,low.le,lt,vc,vd,jp,h.dispatch,h.safe,h.sel,
    fun i => (h.ok' i).1⟩,hd,h1,h.cost,h.exceptions,fun i => ?_⟩
  obtain ⟨r,here⟩ := fromFoot i
  obtain ⟨y,f,near⟩ := fit.feet r _ here
  exact w.permit hv tent cap (M i) act (feet y f _ near) (h.ok' i).2

end OAI.NumberTheory.Langlands.LatticeModifications.Campaign

/-!
## Invoice-approved band is sound
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

universe v w x
open Filter _root_.Topology Set Sampling Wall AG

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {B : Type} [Fintype B] [DecidableEq B]
  {I : Type} {U : UFrame I}
  {Q : Shape (l.roster B)}
  (r : Station I l y) (v : Viewport U) {Z : Finset ℕ}
  (w : Watcher r.v Q) (hv : w.view.Views Z)
  (M : Layout l y Z)
  {N : Type w} {K : Type x} {A : K → Type v}
  [∀ k, Lattice (A k)] [∀ k, Ranked (A k)]
  [∀ k, Lowers (A k)] [∀ k, OrderBot (A k)]
  (q : Harvest.Score r.v Z N K A)
  (a : K → Badges) (ha : ∀ k, (a k).slots = Z)
  (P : ∀ k, Surface (U.Sky (r.poses (a k))) (A k))

namespace Recital
variable {r v w hv M q a ha P}
  {C : Scene Q l.field} {J D : Type}
  [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D] [SMul J C.Strings]
  {G : Plaques J D} {L : Landing l B D} {h g : K → Sticker G C.Strings}
  (Y : Recital r v w hv M q a ha P L h g)

local notation "W[" k "]" =>
  w.wharf r (a k) hv (ha k) C L Sounding.ord M v (P k)
local notation "Note" => Bill C.Strings D (Poster l B)
local notation "st" => w.stand (D := D) (C := C) hv M
include Y

/-- A site pricing the activated offers on this patch. -/
structure Invoice (_Y : Recital r v w hv M q a ha P L h g) (b : Note) (m : N) : Prop where
  honest : L.Honest b.toPacket
  prime : L.Prime b.toPacket
  sel : b.sel.Nonempty
  low (k) (z) (hz : z ∈ b.sel) : q.H + q.fee k m ≤ max ((h k).atD z b.x) 0
  exact (k) (z) (hz : z ∈ b.sel)
      (act : max ((g k).atD z b.x) 0 < (h k).atD z b.x) : q.H + q.fee k m = (h k).atD z b.x

def tight : Harvest.Score r.v Z N K A :=
  { q with band := fun n u m => q.band n u m ∧ ∃ b, st b = u ∧ Y.Invoice b m }

lemma forms (b : Note) (k : K) {R t : ℝ} (pos : 0 < R*t) (u : ℝ) :
    (P k).Forms (q.D k (st b) R t u) (W[k].pole b (R*t)) (fun _ => u) := by
  rw [Y.stage.asks]
  have up := (Y.finance k).paid w hv (ha k) Y.stage.active b
  exact up.forms ((st b).goodCone.wing_smul pos Y.stage.active.wing) u

variable {Y} {b : Bill C.Strings D (Poster l B)} {m : N}

lemma Invoice.country (ib : Y.Invoice b m) (k : K) {R} (pos : 0 < R) :
    W[k].pole b R ⊆ W[k].registry.country U := by
  cases ha k
  obtain ⟨δ,dp,t⟩ := Y.thick
  have sa : w.Sailing r (a k) v C M δ :=
    ⟨(Y.finance k).valid,Y.stage.sees,Y.stage.active,dp,t⟩
  exact fun _ x => sa.country ib.honest ib.prime pos x

variable (Y)

lemma sound : Y.tight.Sound where
  regular := Y.regular
  mono := by
    rintro _ _ _ ⟨_,b,rfl,_⟩ k R t rp tp _ _ le
    exact (Y.forms _ _ (mul_pos rp tp) _).mono (Y.forms _ _ (mul_pos rp tp) _) (fun _ _ => le)
  bound k R t u rp tp := by
    obtain ⟨c,high⟩ := Y.capped k
    have form := (Y.backed k).1.forms (.const (Registry.country_open ..) (u+max c 0-q.H))
    refine ⟨(P k).env (W[k].registry.country U) (fun _ => u+max c 0-q.H), ?_⟩
    rintro _ _ _ ⟨_,b,e,ib⟩
    subst e
    apply (Y.forms b k (mul_pos rp tp) _).le
    refine (form.covers.subdomain (ib.country k (mul_pos rp tp))).down (fun _ _ => ?_)
    obtain ⟨_,hz⟩ := ib.sel
    have := (ib.low k _ hz).trans (max_le_max (high _ _) le_rfl)
    change u + q.fee _ _ ≤ _
    linarith

lemma support [Finite K] :
    ∃ H, ∀ k R t, H ≤ R*t → ∀ b m, Y.Invoice b m →
      q.D k (st b) R t (q.H + q.fee k m) ≤ q.hi k := by
  obtain ⟨δ,dp,thick⟩ := Y.thick
  apply Eventually.exists (f := atTop)
  refine eventually_all.mpr fun k => ?_
  obtain ⟨c,plat⟩ := Y.plateau k
  filter_upwards [eventually_ge_atTop (c / δ), eventually_gt_atTop 0]
    with H le pos R t high b m ib
  have rp := pos.trans_le high
  apply (Y.forms b k rp _).le
  have ct := (div_le_iff₀' dp).mp (le.trans high)
  cases ha k
  have sa : w.Sailing r (a k) v C M δ :=
    ⟨(Y.finance k).valid,Y.stage.sees,Y.stage.active,dp,thick⟩
  exact sa.lives ib.honest ib.prime plat (Y.backed k).2.1 (ib.low k) rp ct

lemma Invoice.pays (ib : Y.Invoice b m) (k : K) {ε μ j t : ℝ}
    (mp : 0 < μ) (jp : 0 < j) (tp : 0 < t)
    {x} (pay : q.D k (st b) j⁻¹ t (q.H + t*(q.ap k+ε) + q.fee k m) ≤ x) :
    W[k].Pays (h k).atD (g k).atD x (q.ap k+ε) μ j (j⁻¹*t) b := by
  intro z hz act
  refine ((Y.forms b k (mul_pos (inv_pos.mpr jp) tp) _).le_iff.mp pay).down fun _ _ => ?_
  rw [← ib.exact k z hz act, mul_assoc, ← mul_assoc j, mul_inv_cancel₀ jp.ne']
  linarith

variable [Finite K]

def Lit (_Y : Recital r v w hv M q a ha P L h g) (b : Note) : Prop :=
  ∃ z ∈ b.sel, ∃ k, max ((g k).atD z b.x) 0 < (h k).atD z b.x

/-- Tent and plaque tests sufficient to produce invoices. -/
lemma issue :
    ∃ tent : BoxTent S, ∃ cap, ∃ test : C.Strings → Finset (Set D),
      (∀ x, ∀ s ∈ test x, s ∈ G.large) ∧
      ∀ n b, Y.Lit b → L.Honest b.toPacket → L.Pure (test b.x) b.toPacket →
        tent.Permit U r.v0.tariff cap (fun _ => n) (st b) →
        ∃ m, q.band n (st b) m ∧ Y.Invoice b m := by
  classical
  cases nonempty_fintype K
  obtain ⟨tent,cap,get⟩ := Y.invoice
  choose th largeH payH using fun k => sticker_tests _ (Y.lc k)
  choose tg largeG payG using fun k => sticker_tests _ (Y.comparator k)
  refine ⟨tent,cap,fun x => Finset.univ.biUnion fun k => th k x ∪ tg k x, ?_, ?_⟩
  · intro x s h
    obtain ⟨k,_,m⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_union.mp m).elim (largeH k x s) (largeG k x s)
  rintro n b ⟨z,hz,hot⟩ hon pure permit
  obtain ⟨m,able,price⟩ := get z (hon.bounded.1 hz) _ hot
  refine ⟨m, able _ _ permit rfl (fun _ va ha => w.staffed hv Y.stage.active va ha b), ?_⟩

  have feeh k y (hy : y ∈ b.sel) := payH k b.x y z (fun s hs => pure.2 s
    (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _, Finset.mem_union_left _ hs⟩)
    y hy z hz)
  refine ⟨hon,pure.1,⟨z,hz⟩,?_,?_⟩
  · intro k y hy
    rw [feeh k y hy]
    exact (price k).1
  intro k y hy
  have feeg := payG k b.x y z (fun s hs => pure.2 s
    (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _, Finset.mem_union_right _ hs⟩)
    y hy z hz)
  rw [feeh k y hy,feeg]
  exact (price k).2

/-! ## Fit the libretto -/

local notation "Ledger" => DispatchList C.Strings D (Poster l B)

/-- Rescue guarantee on one dispatch and player. -/
def SafeLag (_Y : Recital r v w hv M q a ha P L h g)
    (ε μ j : ℝ) (E : Ledger) (keep : E.Id → Prop) (k : K) :=
  ∀ t, ε ≤ t → t ≤ 1 → ∀ x,
    (∀ i, keep i →
      W[k].Pays (h k).atD (g k).atD x (q.ap k+ε) μ j (j⁻¹*t) (E i)) →
      gap (lower ε (q.hi k)) (q.dust k ⊔ x) ≤ ε

/-- Dispatch fit for invoicing at season n. -/
structure Singing (ε μ : ℝ) (n : ℕ) (j : ℝ) (E : Ledger) (keep : E.Id → Prop) : Prop where
  pos : 0 < μ
  budget : Budget (fun i => (E i).foot.area) ((q.budget+ε) / j^Q.dim)
  accepts (i : E.Id) : keep i → Y.Lit (E i) →
    ∃ m, q.band n (st (E i)) m ∧ Y.Invoice (E i) m
  lag k : Y.SafeLag ε μ j E keep k

variable {ε : ℝ}

lemma safe_all (ep : 0 < ε) (port : Port G C.Strings (Poster l B))
    (toll : ∀ k, W[k].TollLaw port (h k).atD (g k).atD (q.ap k + ε)) :
    ∃ μ > 0, ∃ bad > 0, ∀ k j c d E,
      port.Cleared μ μ c d j E → d ≤ j⁻¹ * ε → 1 ≤ j⁻¹ * ε →
      ∀ keep, Exceptions (fun i => (E i).foot.area) keep bad → Y.SafeLag ε μ j E keep k := by
  obtain ⟨μ,pos,tuned⟩ := (show ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < μ ∧ _ from
    Eventually.and self_mem_nhdsWithin (eventually_all.mpr fun k => (toll k).evt ep)).exists
  refine ⟨μ,pos, Eventually.exists (f := 𝓝[>] (0 : ℝ)) ?_⟩
  refine Eventually.and self_mem_nhdsWithin (eventually_all.mpr fun k => ?_)
  obtain ⟨rich,_,dust,gross⟩ := Y.backed k
  have bank : W[k].Bankable port Poster.area Q.dim (factor r (a k) Z) :=
    (Y.finance k).bankable Y.stage.active Y.stage.sees
  filter_upwards [bank.lag (Y.capped k) rich ep (add_nonneg (Y.ap k) ep.le) gross dust]
    with bad lag
  intro j c d E clear high ge keep exc t low top
  have jp := clear.j_pos
  have le := mul_le_mul_of_nonneg_left low (inv_pos.mpr jp).le
  refine lag μ (tuned k) μ c d j E clear keep exc _ (high.trans le) (ge.trans le) ?_
  rwa [← mul_assoc,mul_inv_cancel₀ jp.ne', one_mul]

lemma sing (ep : 0 < ε) :
    ∃ μ n, ∀ᶠ j in 𝓝[>] (0 : ℝ), ∃ E keep, Y.Singing ε μ n j E keep := by
  obtain ⟨tent,cap,test,large,issue⟩ := Y.issue
  obtain ⟨T,ball,wt,V,tame,sale,toll⟩ := Y.supply (ε/2) (half_pos ep)
  obtain ⟨μ,pos,bad,bp,rescue⟩ := Y.safe_all ep (L.port T V)
    (fun k => (toll k).raise (add_le_add le_rfl (half_le_self ep.le)))
  have room : q.budget + ε/2 < q.budget + ε := by linarith
  obtain ⟨n,ev⟩ := sheltered w hv Y.stage.active tent cap tame sale ball Y.one
    room pos ep bp large
  refine ⟨μ,n,ev.mono fun j e => ?_⟩
  obtain ⟨c,d,E,clear,high,ge,cost,exc,permit⟩ := e
  exact ⟨E,_, pos,cost,
    fun i pure hot => issue n _ hot (clear.honest i) pure (permit i),
    fun k => rescue k j c d E clear high ge _ exc⟩

lemma libretto : Y.tight.Libretto := by
  intro ε ep _
  obtain ⟨H,support⟩ := Y.support
  obtain ⟨μ,n,ev⟩ := Y.sing ep
  use n
  intro η eta
  obtain ⟨j,jp,size,deep,base,E,keep,sing⟩ :
      ∃ j > 0, η⁻¹ ≤ j⁻¹ ∧ H ≤ j⁻¹*ε ∧ (∀ z, ‖M.base z‖ ≤ η*j⁻¹) ∧
        ∃ E keep, Y.Singing ε μ n j E keep := by
    have high := tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
    exact Eventually.exists (f := 𝓝[>] (0 : ℝ)) (Eventually.and self_mem_nhdsWithin
      ((high.eventually (eventually_ge_atTop _)).and
        (((high.atTop_mul_const ep).eventually (eventually_ge_atTop _)).and
          (Eventually.and (eventually_all.mpr fun _ =>
            (high.const_mul_atTop eta).eventually (eventually_ge_atTop _)) ev))))
  let Index := {i : E.Id // keep i ∧ Y.Lit (E i)}
  choose site band invoice using fun i : Index => sing.accepts i i.2.1 i.2.2
  refine ⟨⟨j⁻¹, Index, fun i => st (E i),site⟩, size,
    fun i => ⟨band i, _, rfl, invoice i⟩,
    fun _ => base, ?_,
    fun k t low _ i => support k _ _
      (deep.trans (mul_le_mul_of_nonneg_left low (inv_pos.mpr jp).le)) _ _ (invoice i), ?_⟩
  · intro f
    change ∑ i ∈ (f : Finset Index), (st (E i)).area ≤ (q.budget + ε) * j⁻¹^_
    rw [card_pegboard hv Y.stage.sees, inv_pow, ← div_eq_mul_inv]
    have sum := sing.budget (f.map ⟨Subtype.val,Subtype.val_injective⟩)
    rw [Finset.sum_map] at sum
    exact (Finset.sum_le_sum fun _ _ => (M.area_stand ..).le).trans sum
  intro k t low top x pay
  apply sing.lag k t low top x
  intro i kept z hz act
  let i' : Index := ⟨i,kept,z,hz,k,act⟩
  exact Invoice.pays Y (invoice i') k sing.pos jp (ep.trans_le low) (pay i') z hz act

lemma perform : q.Served :=
  ⟨Y.tight.band, fun _ _ _ => And.left, Y.libretto, Y.sound⟩

end Recital
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
