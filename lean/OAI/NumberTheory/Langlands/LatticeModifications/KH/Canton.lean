module

public import OAI.NumberTheory.Langlands.LatticeModifications.Account
public import OAI.NumberTheory.Langlands.LatticeModifications.LanderPostage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Station.Restock
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

/-!
# Plateau campaigns

KH case: the slots are unary and the yaw campaign is stationed through
a visit. We allow the gate (ordinary test tickets) and strike knobs
to vary; this will permit later activation through earlier rooms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH
open Supply PIT Emission Filter Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}

namespace Stay

variable (v : Stay h.plate U y)

abbrev click (n k : ℕ) : Dials I :=
  ⟨k,0,(fun i => (v.sta.K i).Struck v.g n),RoleSpare U⟩

abbrev test (n k : ℕ) := v.sta.dial (v.click n k)

abbrev shoot (W : ℝ) (e : I → ℝ) (f : I → Option Tray) : Shooting h.tape U y :=
  ⟨v.d,v.r,v.T,W,e,f⟩


abbrev lamps (W : I → ℝ) := (h.plate.film.years W).lamp v.r

abbrev mac := (h.plate.film.years (fun _ => 1)).machine v.r

include v in
theorem ci : U.CI := by
  obtain ⟨a,ha⟩ := v.under.nonempty
  exact (v.valid.tempo _ ha).ci

theorem shooting {W} (hw : 0 < W) : ∃ e f, (v.shoot W e f).Booked v.f := by
  have := v.ci
  obtain ⟨e,he⟩ := UFrame.CI.exists_tendsto (U := U)
  exact ⟨(fun i => max W (e i : ℝ)),(fun i => some (v.d.tray i)),
    v.under,v.ok,v.winter,hw,(fun _ => le_max_left ..),
    tendsto_atTop_mono (fun _ => le_max_right ..) (tendsto_natCast_atTop_atTop.comp he),
    fun _ => rfl⟩

abbrev pigment (x : Qty) := v.t.sched.paint v.g (fun i => (x i : ℝ))

def rate {R : Province l} (site : Site R) (x : Qty) (y : ℚ) : ℝ :=
  R.O.gross (v.pigment x) - site.fare v.g v.t x y

end Stay

variable [Serre.Available.{0}] {c : Census} {D : Daylight S}

theorem Permit.aboard (p : Permit D c h) (v : Stay h.plate U y)
    {n k} (nk : n < k) {W} (w : ∀ᶠ i in U.f, 1 ≤ W i) :
    Aboard (v.test n k) (v.lamps W) :=
  let a := v.age p.warm w
  { stock := a.decks.wellStocked
    pad := le_rfl
    trim _ := id
    refills := PIT.Station.refills_struck a.decks.daybreak nk (.of_forall (fun _ _ => id))
      (fun _ => id)
    furnished i := (a.lamp i).toFurnished
    bound := ⟨_,.of_forall fun i => (a.lamp i).unit.le⟩
    positive := a.bright
    full i := (a.lamp i).toFull }


structure Canton (D : Daylight S) (H' : Legend.Patch l)
    (v : Stay h.plate U y) (j : ℕ) {R : Province l} (site : Site R)
    (r : I → Ribbon m.outpost S) (n : ℕ) (a : ℚ) (standard : Bool := true) : Prop
    extends Fief (o := m.outpost) D site v.d v.T v.g j a r n standard where
  holds : Holds H' v.d v.T v.f R j

namespace Canton
variable {standard : Bool}
variable {H' : Legend.Patch l} {v : Stay h.plate U y} {j : ℕ}
  {R : Province l} {site : Site R} {r : I → Ribbon m.outpost S} {n : ℕ} {a : ℚ}
variable (k : Canton D H' v j site r n a standard)
include k

lemma pays_final :
    ∃ K, site.Pays K a standard ∧ ∀ c ∈ v.g, v.t.colors c ∈ K := by
  obtain ⟨K,c,p,b⟩ := k.pays
  exact ⟨_,p,fun x hx => c.isClosed.mem_of_tendsto (v.climate.colors _ (v.sub hx))
    (b.mono fun _ h => h _ hx)⟩

lemma live {x z} (l : XP.Live v.g a x z) :
    R.O.Live (v.pigment x) ((z : ℝ) • site.e) := by
  obtain ⟨_,p,c⟩ := k.pays_final
  let w : v.g → ℝ := fun i => (x i : ℝ)
  let s : Finset v.g := Finset.univ.filter (0 < w ·)
  have ne : s.Nonempty := by
    obtain ⟨i,hi⟩ := l.white.positive j (by simp [k.slots])
    have hj : (j,i) ∈ v.g := by
      by_contra nj
      exact hi.ne' (l.white.supports _ nj)
    exact ⟨⟨_,hj⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,Rat.cast_pos.mpr hi⟩⟩
  have zero i (hi : i ∉ s) : w i = 0 :=
    (Rat.cast_nonneg.mpr (l.white.nonneg _)).eq_or_lt.resolve_right
      (fun hw => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩)) |>.symm
  change R.O.Live (∑ i, w i • S.clock.ink (v.t.side i) (v.t.colors i)) _
  rw [← Finset.sum_subset (Finset.subset_univ s)
    (fun i _ hi => by rw [zero i hi,zero_smul])]
  refine p.live_sum k.holds.honest.sound _ _ _ _ ne (fun i hi => (Finset.mem_filter.mp hi).2)
    (fun i _ => c i i.property) ⟨Rat.cast_nonneg.mpr l.nonneg,?_⟩
  have sum : ∑ i ∈ s, w i = ∑ i ∈ v.g, (x i : ℝ) :=
    (Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => zero i hi)).trans
      (Finset.sum_attach v.g (fun i => (x i : ℝ)))
  rw [sum]
  exact_mod_cast l.le


lemma paint (x : Qty) :
    (R.legend y j).paint v.t v.g (v.sta.here x) = v.pigment x := by
  refine congrArg (v.t.sched.paint v.g)
    (show v.g.focus j (v.sta.here x) = v.sta.here x from ?_)
  funext i
  have : i.val.1 ∈ v.g.slots := Finset.mem_image_of_mem _ i.property
  rw [k.slots,Finset.mem_singleton] at this
  rw [Face.focus_apply, ite_eq_left this]

lemma rate_continuous (x : Qty) : Continuous (v.rate site x) := by
  obtain ⟨_,p,-⟩ := k.pays_final
  exact continuous_const.sub (p.cont.comp
    (continuous_const.prodMk Rat.continuous_coe_real))

end Canton

end OAI.NumberTheory.Langlands.LatticeModifications.KH
