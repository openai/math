module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Treaty
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Manufacture
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Stairwell
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Sunburst
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Wheeling
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Ranked

/-!
# Provisioning prescribed supply from short starters

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open Supply Filter PIT

variable {I : Type} {M : Machine I} {S : Stock M}

/-- Local import plug: the 'load' API. -/
structure CompactStock where
  ammo : (l : Lane) → ℕ → ℕ → Face → Qty → Tokens
  sub (l b j) : starter l b j ⊆ l.cell b j
  marker {l : Lane} {F} (s : F ⊆ l.shape) (pos : 0 < l.n) (b j) :
    (l.marker F b j).word ⊆ starter l b j
  good {l : Lane} {F x} (f : F ⊆ l.shape)
      (s : F.supports x)
      (g : ∀ c, Aligned l.n (x c))
      (h : ∀ c, |x c| ≤ l.n) (b j) :
    let A := ammo l b j F x
    A ⊆ starter l b j ∧ A.Fits F ∧ A.Unmarked ∧ A.width = x

variable (c : CompactStock) {L : I → Lane}

private theorem refill (start : S.Starts L) {b j}
    (d : Drawer S.U S.s.K S.F L S.w.roles b j)
    {y} (w : Wallet S.U S.F L y) :
    let X i := c.ammo (L i) (b i) (j i) S.F (y i)
    (S.Used X ∧ ∀ᶠ i in S.U.f, X i ⊆ (L i).cell (b i) (j i) ∧
      (X i).Unmarked ∧ (X i).width = y i) ∧ S.policy X := by
  intro X
  have h : ∀ᶠ i in S.U.f, X i ⊆ starter (L i) (b i) (j i) ∧
      (X i).Fits S.F ∧ (X i).Unmarked ∧ (X i).width = y i := by
    filter_upwards [d.lane,w.current,w.grid,w.bound] with i p s g t
    exact c.good p.2 s g t ..
  have u := d.usage (h.mono fun _ h => h.1.trans (c.sub ..))
    (h.mono fun _ h => h.2.1) (h.mono fun _ h => h.2.2.1.regular)
  exact ⟨⟨u,h.mono fun _ h => ⟨h.1.trans (c.sub ..),h.2.2⟩⟩,
    start _ _ d _ u (h.mono fun _ h => h.1)⟩

open Finset in
private theorem lane_le {K : Kit} {F} {l l'} (s : K.Leads F l) (s' : K.Leads F l')
    (ne : F.Nonempty) : l.n ≤ l'.n := by
  obtain ⟨t,ht⟩ := ne
  have hz : 0 < l.capacity 0 := by unfold Lane.capacity;omega
  have m : l.dust 0 0 t.1 0 ∈ l.cell 0 0 :=
    mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨_,Face.slot_mem (s.has.2 ht),mem_image_of_mem _ (mem_range.mpr hz)⟩))
  exact s'.le _ (s.has.1 (Lane.cell_subset (Nat.zero_le _) (Nat.zero_le _) m))

private theorem wallet_transfer {L'} (h : Leading S.U S.s.K S.F L)
    (k : Leading S.U S.s.K S.F L') (ne : S.F.Nonempty)
    {y} (w : Wallet S.U S.F L' y) : Wallet S.U S.F L y := by
  have t : ∀ᶠ i in S.U.f, (L i).n = (L' i).n :=
    (h.2.and k.2).mono fun _ a => le_antisymm (lane_le a.1 a.2 ne) (lane_le a.2 a.1 ne)
  refine ⟨w.current,?_,?_⟩
  · filter_upwards [t,w.grid] with _ e g; rw [e]; exact g
  · filter_upwards [t,w.bound] with _ e g; rw [e]; exact g

include c in
theorem Easy.depot (ne : S.F.Nonempty) (bas : S.w.Basic) (e : S.Easy) : S.Depot := by
  obtain ⟨l,ldg,start⟩ := e.starts
  obtain ⟨l',h⟩ := bas.stock.has_heading
  intro A u
  have sp := u.spare.batchSpare
  have ok := u.valid
  have hr := bas.roles.has
  let s := S.s
  let b i := (A i).nextBatch + s.batch
  have bc : Supply.Pocket s.U l b := (ldg.nextBatch sp ok).add_const ldg.1 _
  obtain ⟨j, jc, je⟩ := hr.supply ldg.1
  have draw := ldg.drawer bc jc je
  have late := ldg.later ok (bc.le.mono fun _ x => ⟨Nat.le_add_right ..,x⟩) jc.le
  let m i := (l i).marker s.F (b i) (j i)
  have hm := draw.marker ldg.1
  have me : ∀ᶠ i in s.U.f, (m i).For s.F ∧ s.Gate (m i) :=
    .of_forall fun i => ⟨Lane.marker_for ..,fun _ => Nat.le_add_left ..⟩
  obtain ⟨⟨m',X⟩,stamp,eq⟩ := Stair.stamped M m hm.1 me
  change m' = m at eq
  subst m'
  let a : Stair M := ⟨⟨m,X⟩,fun i => c.ammo (l i) (b i) (j i) s.F,l'⟩
  refine ⟨a,⟨h,?_,?_⟩,?_⟩
  · intro D w cash
    have am := (refill c start draw (wallet_transfer ldg h.leading ne cash.2)).1
    refine ⟨stamp,hm.1,⟨⟨cash.1,am.2.mono fun _ ai => ai.2.2⟩,am.1⟩,?_⟩
    exact am.2.mono fun i ai => Lane.unmarked_before ai.1 ai.2.1 _ _ 0
  · intro D w cash
    have am := (refill c start draw (wallet_transfer ldg h.leading ne cash.2)).1
    constructor
    · have e : (a.sample w).ctx.pre.box.use = (a.sample w).pre.text := Term.sheet_use _
      rw [e]
      exact (late.and am.2).mono fun _ ⟨li,ai⟩ => (li.mono (by rfl) ai.1).disjoint.symm
    · exact (late.and hm.2).mono fun _ ⟨li,mi⟩ => li.mono (by rfl) mi
  · intro w cash
    have am := (refill c start draw (wallet_transfer ldg h.leading ne cash.2)).2
    have mm := start _ _ draw _ hm.1 (by
      filter_upwards [draw.lane,ldg.1.eventually (eventually_gt_atTop 0)] with _ p g
      exact c.marker p.2 g ..)
    exact e.union mm am

/-! Reserve the footprint of a wheel spoke. Manufacture as usual,
but move the anchor into the starter of the second drawer. -/

open Blueprint

private theorem freshPlan (b : S.w.Basic) (e : S.Easy)
    {W} (u : S.Used W) :
    ∃ P, LoomPlan.Sound P S.s S.w.roles ∧ S.Starts (fun i => (P i).l) ∧
      ∀ᶠ i in S.U.f, ∀ t f, Disjoint (W i) ((P i).foot t S.F f) := by
  obtain ⟨l,⟨g,h⟩,k⟩ := e.starts
  obtain ⟨j,y,_,s⟩ := b.roles.after g u.spare.roleSpare
    ((h.and u.valid).mono fun _ a t ht => a.1.le _ (a.2 ht))
  refine ⟨_,LoomPlan.hireFrom_sound g (h.mono fun _ h => h.has) b.roles y,k,?_⟩
  filter_upwards [s,b.roles.hiring] with i s a t f
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  have lt := s x hx
  rw [Blueprint.role_reserve hx'] at lt
  exact (not_lt.mpr (((a (j i)).2 t).2)) lt

private theorem price {p : Blueprint} {F l j K k}
    (o : Blueprint.Open p F l j K k) :
    F.supports (-p.total k) ∧ (∀ c, Aligned l.n ((-p.total k) c)) ∧
    ∀ c, |(-p.total k) c| ≤ l.n := by
  have tot : p.total k = Lane.stretch (mesh k • p.x) (center k) := by
    rw [total,Lane.stretch,Nat.cast_smul_eq_nsmul]
  have neg : F.supports (-p.total k) := by rw [tot]; exact (o.spool.stretch_supp _).neg
  have ca : center k ≤ p.size k := by
    exact (Nat.div_le_self ..).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos p.n))
  have ag (c) : Aligned l.n ((-p.total k) c) := by
    rw [tot]; exact (o.spool.stretch_aligned _ _).neg
  have bd c : |(-p.total k) c| ≤ l.n := by
    rw [tot, Pi.neg_apply, abs_neg, abs_of_nonneg (o.spool.stretch_nonneg _ _)]
    exact (o.spool.stretch_mono ca _).trans (o.spool.le _)
  exact ⟨neg,ag,bd⟩

open Forge

variable {p : Forge M} {P : I → LoomPlan}

def Charged (S : Stock M) (p : Forge M) (θ : ℚ →+ Entry I Idle) :=
  ∀ P, LoomPlan.Sound P S.s S.w.roles → ∀ t,
    p.Deploy θ S.E (p.pack P t S.F S.E.guard (p.maxRef P))

include c in
private theorem capsule (e : S.Easy) (start : S.Starts fun i => (P i).l)
    (plan : LoomPlan.Sound P S.s S.w.roles)
    {θ} (batch : p.blueprint.batch = 0)
    (charge : S.Charged p θ) (t) :
    ∃ x, p.Deploy θ S.E x ∧ S.policy x.grid.whole ∧ x.foot = p.footprint P t S.F := by
  let bp := p.blueprint
  let l i := (P i).l
  let j i := (P i).j t
  have r := plan.reaches t
  let k := p.maxRef P
  have deploy := charge P plan t
  let z := p.pack P t S.F S.E.guard k
  have opened : ∀ᶠ i in S.U.f, Blueprint.Open bp S.F (l i) (j i) (S.s.K i) (k i) := by
    filter_upwards [r.growing.canSpool (bp.n+1) deploy.axis.supports deploy.axis.nonneg,
      r.lane,r.pocket.le,(r.drawer bp.batch).batch.le] with i spool lane role bat
    have ck := cap_spec (show k i ≤ _ from le_rfl)
    exact ⟨lane,bat,role,ck.2,spool _ ck.1⟩
  have chip : ∀ᶠ i in S.U.f, z.grid.all i ⊆ (l i).cell bp.batch (j i) := by
    filter_upwards [opened] with i o
    exact Finset.biUnion_subset.mpr fun _ _ => o.supplies.chip_in _
  let y i := - bp.total (k i)
  have w : Wallet S.U S.F l y :=
    ⟨opened.mono fun _ o => (price o).1,opened.mono fun _ o => (price o).2.1,
      opened.mono fun _ o => (price o).2.2⟩
  let A i := c.ammo (l i) (bp.batch+1) (j i) S.F (y i)
  obtain ⟨⟨(u : S.Used A),a⟩,pol⟩ := refill c start (r.drawer (bp.batch+1)) w
  let x : p.Box := fun i => {z i with anchor := A i}
  refine ⟨x,⟨⟨deploy.usage,deploy.grows,?_⟩,deploy.axis,deploy.license⟩,?_,rfl⟩
  · filter_upwards [deploy.loaded,a,u.fits,u.regular,opened] with i d a f g o
    refine ⟨d.chip,d.disj,d.spark,(subset_pouch a.1 f g).trans Finset.subset_union_right,
      fun k => Finset.disjoint_left.mpr fun _ v w => ?_,a.2.2,d.aux⟩
    have eq := (Lane.cell_addr (a.1 v)).symm.trans (Lane.cell_addr (o.supplies.chip_in k w))
    exact Nat.succ_ne_self _ (congrArg Supply.Addr.batch eq)
  · have uc : S.Used z.grid.all :=
      deploy.usage.mono (deploy.toReady.whole.mono fun _ h => Finset.subset_union_left.trans h)
    refine e.union (start _ _ (r.drawer bp.batch) _ uc ?_) pol
    filter_upwards [chip] with i h
    have eq : (l i).capacity bp.batch = 4*((l i).n+1) := by
      rw [show bp.batch = 0 from batch]
      simp [Lane.capacity,Lane.history]
    rwa [Lane.cell,eq] at h

include c in
theorem Easy.wheel (b : S.w.Basic) (e : S.Easy)
    {σ : Type} [Finite σ] {p : σ → Forge M} {θ}
    (f : ∀ a, S.Charged (p a) (θ a)) (batch : ∀ a, (p a).blueprint.batch = 0)
    {W} (u : S.Used W) :
    ∃ z : Wheel p, z.Ok S.E θ ∧ (∀ a, S.policy (z a).grid.whole) ∧
      (∀ a, apartFrom S.s W (z a).grid.whole) := by
  obtain ⟨P,s,k,fresh⟩ := freshPlan b e u
  obtain ⟨t,inj⟩ := Countable.exists_injective_nat σ
  choose z d pol eq using fun a =>
    capsule c e k s (batch a) (f a) (t a)
  refine ⟨z,⟨d,fun a b ne => ?_⟩,pol,fun a => ?_⟩
  · filter_upwards [s.inj] with i g
    change Disjoint ((z a).foot i) ((z b).foot i)
    rw [eq,eq]
    exact (P i).disjoint_foot g (inj.ne ne) ..
  · filter_upwards [fresh,(d a).toReady.whole] with i f h
    rw [eq] at h
    exact Disjoint.mono_right h (f _ _)

end Stock
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest

/-!
# From spokes to prisms and spires
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open Supply Filter PIT

variable {I : Type} {M : Machine I} {S : Stock M}
open Forge
variable {p : Forge M} {θ : ℚ →+ Entry I Idle} {x : p.Box}

private theorem paneled (d : p.Deploy θ S.E x) :
    ∀ᶠ i in S.U.f, Paneled (x.grid.rack i) := by
  filter_upwards [d.loaded] with i h
  exact ⟨p.net.mode i,inferInstance,(x i).panel,
    fun j a => (h.spark j a).1,fun j => (h.chip j).plain,p.net.select i,rfl⟩

private theorem cord (mode : ∀ i, Unique (p.net.mode i))
    (nz : p.x ≠ 0) (axis : p.Axis S.s θ) {E k q}
    (slice : p.Slice S.s E k θ 1 q) : S.Cord q (θ 1) := by
  obtain ⟨Y,r,_,g⟩ := slice
  obtain ⟨f,n,press,_⟩ := g (fun _ => default)
  refine ⟨Nat.succ_pos _,axis.width.symm ▸ nz,?_,Y,r,f,?_,?_⟩
  · rw [axis.year,axis.width]
  · filter_upwards [n] with i h a b e
    obtain ⟨v,h⟩ := h a b e
    exact ⟨v,h _ (Subsingleton.elim ..)⟩
  · filter_upwards [press] with i h
    exact ⟨_,h.mono fun _ _ _ ⟨_,a⟩ => ⟨a.1.plain,a.2.1⟩⟩

private lemma gate_walk {s : Station I} {g : Guard M} {i : I}
    (h : p.Loaded s g (x i)) (c : g.Coherent i)
    (z : (M.bench i).S.Region) (j) {u v} (a : u ⊆ v) :
    let f := (x.grid.rack i).walk j u v
    g.accepts i f ∧ (M.bench i).s.Supports z f.arr := by
  have regr {d d' X Y} (f : Car (M.R i) (M.bench i).A d X Y) (eq : d = d') :
      g.accepts i f → (M.bench i).s.Supports z f.arr →
        g.accepts i (f.regrade eq) ∧ (M.bench i).s.Supports z (f.regrade eq).arr := by
    cases eq; exact fun l m => ⟨l,m⟩
  have eq : deg ((x.grid.rack i).bag (v \ u)) =
      ((x.grid.rack i).pos v).g - ((x.grid.rack i).pos u).g :=
    (x i).panel.grade_split h.disj a
  dsimp only
  rw [Rack.walk, Rack.take, dite_eq_left eq]
  exact regr _ _ (h.guard c j _) (supported x ..)

theorem spoke_launch (mode : ∀ i, Unique (p.net.mode i)) (nz : p.x ≠ 0)
    (b : S.E.Basic) (d : p.Deploy θ S.E x) :
    ∃ l : Launch M Idle, l.OK S.E S.w.roles ⊥ ∧
      (∀ i, l.all i ⊆ x.grid.whole i) ∧ l.fee = θ 1 ∧ S.Cord l.q l.fee := by
  let l : Launch M Idle := ⟨_,θ 1,x.grid.slice 1 0⟩
  have sub (i) : l.all i ⊆ x.grid.whole i := by
    apply Finset.biUnion_subset.mpr
    intro v _
    change undeg (deg ((sectionAt _ 1 0 v).biUnion _)) ⊆ _
    rw [undeg_deg]
    exact (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _)).trans
      Finset.subset_union_left
  have fits := (d.grows.eventually (eventually_ge_atTop 1)).mono
    (fun i h => show Arc.Fits (x i).k 1 (0 : p.Rails → ℕ) from Arc.fits_one h)
  have slice := slice_box (b := 0) d.usage d.axis one_pos d.loaded fits
  refine ⟨l,⟨?_,d.axis.gridFee _,?_,?_,?_,fun q h => d.license 1 one_pos q (slice q h)⟩,
    sub,rfl,cord mode nz d.axis (slice _ (.of_forall fun _ => rfl))⟩
  · filter_upwards [d.loaded,fits] with i h f
    refine ⟨h.sound,?_⟩
    change (l.q i).HasWidth ((θ 1).year i)
    rw [(d.axis.coordinates 1).2]
    exact h.width f
  · exact d.usage.mono (d.toReady.whole.mono fun _ t => (sub _).trans t)
  · intro v w vw
    filter_upwards [d.loaded,b.guard] with i h c j _ _
    exact (gate_walk h c.1 ⊥ j (Arc.mono _ 1 0 vw)).2
  · intro v w vw
    filter_upwards [d.loaded,b.guard] with i h c j _ _
    exact (gate_walk h c.1 ⊥ j (Arc.mono _ 1 0 vw)).1

variable {σ : Type}

private lemma hold_many (e : S.Ideal) {A : σ → I → Tokens}
    (h : ∀ a, S.Holds (A a)) (t : Finset σ) :
    S.Holds fun i => t.biUnion fun a => A a i := by
  classical
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.biUnion_empty]
    exact ⟨Usage.empty,e.empty⟩
  | @insert a _ _ ih =>
    simp only [Finset.biUnion_insert]
    exact (h a).join e ih

variable [Finite σ] {p : σ → Forge M} {θ : σ → ℚ →+ Entry I Idle}

theorem Easy.prism (c : CompactStock) (b : S.E.Basic) (e : S.Easy)
    (f : ∀ a, S.Charged (p a) (θ a)) (batch : ∀ a, (p a).blueprint.batch = 0)
    {W} (u : S.Used W) :
    ∃ A : Atlas M (dims p), S.Prism (S.E.stencil 0 θ) A 0 θ ∧
      apartFrom S.s W A.whole ∧ A.origin = .unit _ := by
  obtain ⟨z,h,pol,dj⟩ := e.wheel c b.toBasic f batch u
  let := Fintype.ofFinite σ
  have eq : z.atlas.whole = fun i => Finset.univ.biUnion fun a => (z a).grid.whole i := by
    funext i
    unfold Atlas.whole
    dsimp [Wheel.atlas]
    rw [Batch.use_unit,Finset.empty_union]
  have stock : S.Holds z.atlas.whole := by
    rw [eq]
    exact hold_many e.toIdeal (fun a => ⟨(h.deploy a).usage.mono (h.deploy a).whole,pol a⟩) _
  refine ⟨_,⟨wheelLaw.licit b h,fun a => paneled (h.deploy a),stock.used,stock.policy,rfl⟩,?_,rfl⟩
  rw [eq]
  filter_upwards [eventually_all.mpr dj] with _ h
  exact (Finset.disjoint_biUnion_right ..).mpr fun a _ => h a

theorem Prism.grid (e : S.Ideal) (dep : S.Depot)
    {d : σ → ℕ} {A : Atlas M d}
    (h : S.Prism (S.E.stencil 0 θ) A 0 θ)
    {s : Lab.Stencil σ S.F} (dir : ∀ a, S.E.head.lab (θ a 1) = s.dir a) :
    S.Grid s d := by
  obtain ⟨x,w,dj⟩ := draw_lab dep s.origin h.used
  rw [← x.tokens_pkt] at dj
  let B : Atlas M d := { A with origin := x.pkt.val.box }
  have sub : ∀ᶠ i in S.U.f, B.whole i ⊆ tokens x.pkt i ∪ A.whole i :=
    .of_forall fun _ => Finset.union_subset_union (by rfl) Finset.subset_union_right
  refine ⟨B,x.pkt.val.tag,θ,?_,h.paneled,((holds x.pkt).used.union h.used).mono sub,
    e.mono (e.union (holds x.pkt).policy h.policy) sub,?_⟩
  · refine { h.licit with
      origin := Upper.parcel x.toWord.pkt
      rank := x.rank
      fresh := fun a => dj.mono fun _ u => Disjoint.mono_right ?_ u }
    let := Fintype.ofFinite σ
    intro _ t
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,t⟩)
  · exact congrArg₂ Lab.Stencil.mk w.symm (funext dir).symm

end Stock

open Supply PIT Emission

private lemma sun {F : Face} (ne : F.Nonempty) {z} (pos : ∀ c : F, 0 < (z c : ℚ)) :
    F.Sunray (F.extend z) := by
  refine ⟨F.supports_extend z, Face.extend_nonneg (fun c => (pos c).le), fun e => ?_⟩
  obtain ⟨c,hc⟩ := ne
  have g := F.pack_extend z
  rw [e, map_zero] at g
  exact (pos ⟨c,hc⟩).ne (congrFun g _)

theorem armed {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
    (c : Stock.CompactStock) (P : Bonus.Port K T)
    {π} (e : (stock P π).Easy)
    (ne : P.F.Nonempty) (basic : (stock P π).E.Basic)
    (p : P.x.Buttons) (s : ℕ → ℕ)
    (charge : ∀ w, P.F.Sunray w → (stock P π).Charged (P.x.axis p s P.m w) w.path) :
    (stock P π).Arsenal s := by
  have works {σ : Type} {L : Daylot σ} (ok : L.Ok P.F s) (a : σ) :
      (stock P π).Charged (P.x.spokes p P.m L a) (L.ray a).path := by
    rw [Years.spokes_eq ok]
    exact charge _ (ok.sun a)
  let S := stock P π
  have dep := e.depot c ne basic.toBasic
  have dir (z : P.F → ℚ) :
      S.E.head.lab (Qty.path (I := I) (P.F.extend z) 1) = z := by
    change P.F.pack ((1:ℚ) • P.F.extend z) = _
    rw [one_smul,P.F.pack_extend]
  have ray {z : P.F → ℚ} (hz : S.E.head.cone.Pos (Lab.qr z)) :=
    sun ne (z := z) (fun a => by exact_mod_cast show (0:ℝ) < ↑(z a) from hz a)
  refine ⟨e.toIdeal,dep,?_,?_,?_⟩
  · intro z hz A u
    let w : Qty := P.F.extend z
    let L : Daylot Unit := ⟨fun _ => w, fun _ => w.height s⟩
    have ok : L.Ok P.F s := ⟨fun _ => ray hz,fun _ => rfl⟩
    obtain ⟨x,t,pol,dj⟩ := e.wheel c basic.toBasic (works ok) (fun _ => rfl) u
    obtain ⟨l,a,sub,q,g⟩ := Stock.spoke_launch (S := S)
      (fun _ => inferInstanceAs (Unique Unit)) (ok.sun ()).3 basic (t.deploy ())
    exact ⟨l,a,(dj ()).mono fun i v => v.mono_right (sub i),
      (congrArg S.E.head.lab q).trans (dir _), e.mono (pol ()) (.of_forall sub),g⟩
  · intro A u
    let L := P.F.daylot s
    have ok : L.Ok P.F s := Face.daylot_ok (by rfl)
    obtain ⟨B,g,dj,id⟩ := e.prism c basic (works ok) (fun _ => rfl) u
    have eq : S.E.stencil 0 (fun a => (L.ray a).path) = P.F.window P.F :=
      Years.stencil_spokes
    exact ⟨B,_,eq ▸ g,dj,id⟩
  · intro σ _ t pos
    let w (a : σ) : Qty := P.F.extend (t.dir a)
    let L : Daylot σ := ⟨w, fun a => (w a).height s⟩
    have ok : L.Ok P.F s := ⟨fun a => ray (pos a),fun _ => rfl⟩
    obtain ⟨_,g,_⟩ := e.prism c basic (works ok) (fun _ => rfl) Usage.empty
    exact ⟨L.degree,fun a => (ok.sun a).le s,g.grid e.toIdeal dep (fun _ => dir _)⟩

theorem treaty (c : Stock.CompactStock) : TreatyLaw where
  easy {I K _ T _} P {p s d} h {π} e :=
    armed c P e h.nonempty h.basic p s fun w ray _ plan t => by
      have u := h.sun w ray
      have z := Forge.ready_pack (t := t) plan ray.supports ray.nonneg (Forge.grows_max plan _)
        (.of_forall fun _ => le_rfl) (h.stocks.axis_stock s h.sound P.F w _ _)
      exact ⟨z,u.axis,u.license _ {z.usage with roles := .of_forall fun _ _ _ => trivial} _ z.grows⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
