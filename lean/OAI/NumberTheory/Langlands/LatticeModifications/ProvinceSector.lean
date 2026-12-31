module

public import OAI.NumberTheory.Langlands.LatticeModifications.Legend.Patch.Regular
public import OAI.NumberTheory.Langlands.LatticeModifications.Hire
public import OAI.NumberTheory.Langlands.LatticeModifications.Winter

/-! # Putting the burner together -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Custodian Boiler Supply Vacuum
open Mirror (Gear)

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p}

private lemma Terrain.Express.behind
    {I : Type} {U : UFrame I} {y} {T : I → Terrain l y}
    {z q B r} (h : Terrain.Express U z T q B r)
    {f} (v : Terrain.On U f B.inventory z)
    {Z X Y} (a : Spark.Listed B.inventory Z X) (b : Spark.Listed B.inventory Z Y)
    (lag : B.Lags Y X) :
    Terrain.Behind U z Y X := by
  intro j hj
  obtain ⟨x,mem,fast⟩ := (v.sub a.sub).flight.fastest
    (show j ∈ X.slots from (b.slots.trans a.slots.symm) ▸ hj)
  refine ⟨x,mem,?_⟩
  intro y s
  obtain ⟨m,s⟩ := Badges.mem_atSlot.mp s
  obtain ⟨z,t,u,l⟩ := lag y m
  have hh := h.fast (b.sub m) (a.sub t) u l
  by_cases e : z = x
  · exact e ▸ hh
  exact (fast _ (Badges.mem_atSlot.mpr ⟨t,u.symm.trans s⟩) e).trans hh

private lemma listed_exists {A : Badges} {Z} (e : Z ⊆ A.slots) (n : Z.Nonempty) :
    ∃ X, Spark.Listed A Z X := by
  let X : Badges := A.filter (fun x => x.slot ∈ Z)
  have h : X.slots = Z := by
    ext j
    constructor
    · intro t
      obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp t
      exact (Finset.mem_filter.mp m).2
    · intro t
      obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp (e t)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨m,t⟩)
  exact ⟨X,Finset.filter_subset ..,Finset.image_nonempty.mp (show X.slots.Nonempty from h.symm ▸ n),h⟩

private lemma allowed_eq (A : Badges) (Z) : Boiler.Allowed A Z = Spark.Listed A Z :=
  funext fun _ => propext
    ⟨fun a => ⟨a.sub,a.ne,a.slots⟩,fun a => ⟨a.sub,a.ne,a.slots⟩⟩

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  [BroadcastKit.{1}] [ServiceKit.{1}]
  {K : LabelKit} {R : RateAtlas K}
  {H : Fleet R p} {fit : l.Quake → Prop} {P : Legend.Patch l}
  {T : Crystal.Tuning} {M : Manometer}

namespace Ride

lemma furnace (wd : 0 < S.clock.totalDim) (awake : H.Awake fit P T)
    (d : Ride H fit)
    {B : Shelf} (e : B.inventory = d.mask)
    {r : d.I → RateCard} (exp : Terrain.Express d.U d.z d.T (H.ore S) B r)
    {D} (mem : d.t ∈ D) (reg : P.Regular d.f D M)
    {g : d.I → Gear} {m : ∀ i, Dust.Mill (g i).N Badge}
    {k : d.Train g (fun i => (m i).b)} (u : Rise k)
    (pl : Spark.Plugged d.q k d.U d.mask)
    (year : ∀ᶠ i in d.U.f, Boiler.Fired (g i) B.inventory (m i))
    (wx : (∀ j ∈ d.f.slots, (d.y j).Ordinary) ∨ (∀ᶠ i in d.U.f, 1 ≤ (g i).c.W)) :
    Furnace M T.list S.clock.totalDim B (d.t.volume d.f) r d.box m := by
  refine {
    year := year
    width := u.morning.width
    faster := exp.fast
    speed := exp.speed
    sector := ?_
  }
  intro Z sub ne
  have valid : Terrain.On d.U d.f B.inventory d.z := e.symm ▸ d.valid
  obtain ⟨σ,L,op,geo⟩ := reg _ mem d.climate.toLegal B valid.face Z sub ne
  have ex : ∃ X, d.ok Z X := listed_exists (e ▸ sub) ne
  have wel := awake.housed d L op
  have fit := geo (awake.mix d L op ex) _ wx
  have peg : Fintype.card (S.Pegboard Z) = L.O.dim := by
    unfold FieldSetup.Pegboard
    rw [op.honest.dim,Fintype.card_prod,Fintype.card_coe,ClockData.card_osc,Nat.mul_comm]
  have same : Boiler.Allowed B.inventory Z = d.ok Z := by rw [allowed_eq,e]
  refine ⟨σ,L.O,L.width d.t,wallet k L,d.still L, {
    fits := fit
    meter := ?_
    trusted := ?_
    peg := peg
    broadcast := same.symm ▸ (u.recording pl L).broadcast
    concerts := ?_
  }⟩
  · rw [same]
    intro A a
    exact (Spark.wallet_bounty L u.morning.good a.sub).trans
      (EventuallyEq.symm (exp.exact (e.symm ▸ a.sub) a.ne))
  · let s : Shelves g := fun i => (g i).fullShelf
    have stock : ∀ᶠ i in d.U.f, Spark.Equipped (s i) :=
      year.mono fun _ h => ⟨h.gear.stock _,fun _ => trivial⟩
    have trust := wel.trusted u pl wd op.honest stock
    have lag {X Y} (x : d.ok Z X) (y : d.ok Z Y) (l : B.Lags Y X) :
        Terrain.Behind d.U d.z Y X :=
      exp.behind valid (Z := Z) (e.symm ▸ x) (e.symm ▸ y) l
    rw [same]
    exact ⟨s, _, { trust with
      par x y z c l := trust.par x y z c (lag x y l)
      warm x y z c l := trust.warm x y z c (lag x y l) }⟩
  · rw [same,peg]
    exact wel.gigs ex

end Ride

set_option backward.isDefEq.respectTransparency.types false in
lemma Fleet.Awake.steams (wd : 0 < S.clock.totalDim) (awake : H.Awake fit P T)
    {ω : FrostCode S.clock.totalDim}
    (ig : ∀ M, Ignites M T.list S.clock.totalDim (ω.dial M))
    {y} {f} {D : Set (Terrain l y)} (reg : P.Regular f D M) :
    H.Steams fit f D M ω := by
  intro N le I C _ _ _ _ _ _ _ _ _ U _ V T' t z g B r m k mem fits member morning pl exp year wx
  let d := Ride.start fit morning.climate fits morning.valid member g
  have u : Ride.Rise (d := d) k := ⟨awake.base d,Ride.start_allows ..,morning⟩
  exact (ig N).fires le (d.furnace wd awake rfl exp mem reg u pl year wx)

end OAI.NumberTheory.Langlands.LatticeModifications
