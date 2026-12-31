module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ride.Rise
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.Sees
import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceFreight

/-!
# Pose posters

Variant of `Fare` readings with an arbitrary site map; the
profile indexed by a fee still captures the home offer, and when
there is room, its rank is the era value.

The reading requires no geography: validity of capsule over the era
and physical solvency suffice.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ride

open Filter Mirror Epic Custodian
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p}
  {H : Fleet R p} {fit : l.Quake → Prop} (d : Ride H fit)

variable {X : Type*} {A : Badges} (site : ∀ i, d.r.poses A i → X)

/-- Read a site fee on the sky of poses. -/
def headline (a : X → ℝ) (x : d.U.Sky (d.r.poses A)) : ℝ :=
  limUnder x.f (fun e => a (site e.1 e.2))

lemma tendsto_headline {c : ℝ} {a : X → ℝ} (h : 0 ≤ a) (b : ∀ y, a y ≤ c)
    (x : d.U.Sky (d.r.poses A)) :
    Tendsto (fun e => a (site e.1 e.2)) x.f (𝓝 (d.headline site a x)) := by
  let r : _ → Set.Icc 0 c := fun e : Σ i, d.r.poses A i =>
    ⟨a (site e.1 e.2), h _, b _⟩
  have t : Tendsto (fun e => a (site e.1 e.2)) x.f (𝓝 (x.read r).val) :=
    (continuous_subtype_val.tendsto _).comp (x.tendsto_read r)
  rwa [show d.headline site a x = _ from t.limUnder_eq]

variable [Serre.Available.{0}]

/-- Poster captured by a full era plate when there is room. -/
def poster (h : d.box.valid A) (a : X → ℝ) :=
  (d.box.surface A h).env (d.r.Home d.U A) (d.headline site a)

section
variable {g : d.I → Gear} {b : Books g} (k : d.Train g b)

/-- Era register for a poster. -/
abbrev journal :=
  Spark.reg k d.U d.T (H.ore S) A site

/-- Poster shipment (at gear width). -/
abbrev convey (A : Badges) :=
  Spark.ship k d.T d.t (H.ore S) A

variable {d site k}

lemma Rise.journal_fiscal (u : Rise k) (e : A ⊆ d.mask) (h : A.Nonempty) :
    (d.journal site k).Fiscal (d.t.sched.harvest A) :=
  Spark.Solvent.reg_fiscal u.solvent e h site

variable {a : X → ℝ}

/-- Billing correctness at a fixed fee. -/
structure Prints (d : Ride H fit) {g : d.I → Gear} {b : Books g}
    (site : ∀ i, d.r.poses A i → X) (k : d.Train g b)
    (v : d.box.valid A) (a : X → ℝ) : Prop where
  forms : (d.box.surface A v).Forms (d.poster site v a) (d.r.Home d.U A) (d.headline site a)
  value : (d.journal site k).crate.value a = rk (d.poster site v a)
  capture : ∃ E, (d.journal site k).crate.Full a E ∧
    (d.convey k A).Captures d.v (d.poster site v a) E

lemma Rise.prints (u : Rise k) (e : A ⊆ d.mask) (h : A.Nonempty) {v : d.box.valid A}
    (room : (d.journal site k).crate.Room a) : d.Prints site k v a := by
  have healthy := (u.journal_fiscal (site := site) e h).special.healthy
  have charge : (d.r.store A site).Charges a (d.headline site a) := by
    obtain ⟨ha,c,-,b⟩ := room
    exact fun x _ => d.tendsto_headline site ha b x
  have eq : (d.convey k A).crate (d.r.store A site) d.U = (d.journal site k).crate :=
    Spark.ship_eq_reg _ _ _ _ _ _ _
  rw [← eq] at healthy room
  have fit := u.allows.fits site
  obtain ⟨Y,E,f,full,cap⟩ := Shipment.sees fit v healthy room charge
  have p : d.poster site v a = Y := f.env
  refine ⟨by rw [p]; exact f, ?_, E, eq ▸ full, p.symm ▸ cap⟩
  rw [← eq]
  exact (Shipment.sees_value fit v healthy room charge).symm

end

end OAI.NumberTheory.Langlands.LatticeModifications.Ride
