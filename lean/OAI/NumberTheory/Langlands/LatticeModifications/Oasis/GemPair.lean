module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Empire
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Blueprint
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Ticket

/-!
# Rectangle reservation at one era swarm
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Stereo Almanac Supply Cuisine Tide PIT Anchor _root_.Filter _root_.Topology
open ArithmeticShtukas.UV Origin

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {I : Type} {U : UFrame I}
  {D : Daylight S} {R : Rig s o l} {x : Slab o l a U} {g : Dial l a} {W : I → ℝ}

namespace Dial
variable {p : Nat.Primes} {l : S.Scope p}
  (g : Dial l a) (ρ : ℝ) (v : I → Venue l fun _ => a)

abbrev seed : Origin l a :=
  ⟨g.n,ρ,g.j,g.w⟩

abbrev spin (i : Pose l × Pose l) : g.b.Invoice v :=
  ⟨port i.1 i.2, (i.1.price,i.2.price), ((g.seed ρ).fleck i.1 _ _).center⟩

abbrev chip (j) (f : Pose l) : Ruby v j :=
  ⟨(g.seed ρ).fleck f _ _, f.price⟩

end Dial

namespace Gem

local notation "heat" => R.fire x g W
local notation "M" => R.auto x g W

structure Coins (m : Gem R x g W) (ρ : ℝ) (Q : StripPair l U heat) : Prop where
  left q A f :
    cut Q.x q A f = (m.left (g.chip ρ _ _ f)).portion U x.m q A
  right q B f :
    cut Q.y q B f = (m.right (g.chip ρ _ _ f)).portion U x.m q B

structure Roll (D : Daylight S) (m : Gem R x g W) (ρ : ℝ) (Q : StripPair l U heat) :
    Prop extends Coins m ρ Q where
  valid : m.Valid
  licensed : x.Licensed D R.ask g
  locked : (g.seed ρ).Locked U g.pair.x (venues x.T)
  workshop : Workshop R x g W

namespace Roll

variable {m : Gem R x g W} {Q : StripPair l U (R.fire x g W)} {ρ : ℝ} (h : Roll D m ρ Q)
  {Ω : Plaque S} {q r : Qty} {A C : Batch (R.auto x g W).N}

include h

local notation "spin" => g.spin ρ (venues x.T)
local notation "both" => m.boilers.wrap.k (q+r) (A.mul C)

lemma good {i} (sale : (g.seed ρ).Offer Ω i.1 i.2) : (spin i).Good U Ω :=
  sale.good h.locked

variable (wx : g.bayX.Wide q) (wy : g.bayY.Wide r) (ax : Swarm (x.m.station U g.pair.fx) q A) (ay : Swarm (x.m.station U g.pair.fy) r C)
include wx wy ax ay

lemma spins {i} (sale : (g.seed ρ).Offer Ω i.1 i.2)
    {X Y} (ex : ballot U heat A X = cut Q.x q A i.1)
    (ey : ballot U heat C Y = cut Q.y r C i.2) :
    ballot U heat (A.mul C) (rect heat A C X Y) = both (spin i) := by
  apply h.workshop.grids h.valid _ (h.good sale).toValid wx wy ax ay
  · exact ex.trans (h.left ..)
  refine (ey.trans (h.right ..)).trans ?_
  have e : m.right (g.rubyY (spin i)) = m.right (g.chip ρ _ _ i.2) :=
    h.valid.smoothR _ _ rfl sale.right_blot
      (h.licensed.pass.approval.sync.mono fun i m => sale.right_center i m.2)
  rw [← e]

attribute [local instance] meal_complete
variable [U.CI]

lemma base : Base (g.seed ρ) Q.x Q.y m.boilers.recipe q r A C := by
  intro Ω f z sale X Y ex ey
  rw [h.spins wx wy ax ay (i := (f,z)) sale ex ey]
  exact sweep_le (h.good sale)

lemma numeric {k} (ord : x.Orders g k) (e : k.fare = q+r)
    {z d c} (ab : Swell M (x.m.station U g.pair.face) (q+r) (A.mul C) z d c)
    {pairs : Finset (Pose l × Pose l)}
    (sale : ∀ i ∈ pairs, (g.seed ρ).Offer Ω i.1 i.2) {target}
    (ask : target ≤ rk (pairs.sup fun i => (x.book o g k).couponW U W (spin i).plaint)) :
    Numeric (g.seed ρ) Q.x Q.y q r A C pairs (c * target) := by
  classical
  rw [← e] at ab
  have co := (h.workshop.bylaw h.valid).floor ord ab
  rw [e] at co
  intro X Y ex ey
  refine (mul_le_mul_of_nonneg_left ask co.nonneg).trans ?_
  have a := co.quoteCost Ω (pairs.image spin) (by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
    exact h.good (sale i hi))
  rw [Finset.sup_image,Finset.inf_image] at a
  have e : pairs.inf (fun i => ballot U heat (A.mul C) (rect heat A C (X i.1) (Y i.2))) =
      pairs.inf (fun i => both (spin i)) := by
    refine Finset.inf_congr rfl fun i hi => ?_
    exact h.spins wx wy ax ay (sale i hi) (ex _ (sale i hi).left) (ey _ (sale i hi).right)
  rw [e]
  exact a.ge

end Roll
end Gem
end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
