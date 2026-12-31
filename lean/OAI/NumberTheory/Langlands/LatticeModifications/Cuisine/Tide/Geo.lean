module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Bridge
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Geo: regular syntax and supply of Swells at an Era station. Movement of Swells and Buoys across a Bridge.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

open scoped Topology
variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}
variable {q : Qty} {w : I → Qty} {d : I → Marker} {c : ℝ}
variable {a : Batch x.M.N} {b : Batch y.M.N}


abbrev White (x : Lot K I) := x.hedge.st.F.White
abbrev Ship (x : Lot K I) := Swell x.M x.hedge.st
abbrev Afloat (x : Lot K I) (t : Buoy I K) (c : ℝ) :=
  Ship x t.fare (t.batch x) (fun i => (t.bag i).width) t.mark c

/-- Data used in transport by loan. -/
structure Geo (x : Lot K I) where
  vol : Qty → ℝ
  cal : Calories x.hedge.st x.v.lamp vol
  continuous : Continuous vol
  worth : Worthy x.hedge.st x.v.lamp vol
  trim : x.hedge.st.trim = RoleSpare x.U
  float {t : Buoy I K} : t.Valid x → ∃ c, Afloat x t c
  stores : ∃ d, ∀ q, White x q → ∀ c, 0 < c →
    ∃ t : Buoy I K, t.fare = q ∧ t.mark = d ∧ t.Valid x ∧ Afloat x t c

namespace Geo

variable (X : Geo x) (Y : Geo y)

lemma pos (h : White x q) : 0 < X.vol q := X.cal.pos h

include X

lemma swarm (p : Ship x q a w d c) :
    Swarm x.hedge.st q a := p.marked.swarm X.cal.pad.ge p.white

lemma tandem (p : Ship x q a w d c) (S T) :
    Tandem x.hedge.st x.v.lamp S T q a :=
  X.cal.tandem (X.swarm p) S T

lemma holds (p : Ship x q a w d c) : Holds x a := X.worth.fits p

omit X [Serre.Available] in
lemma sound_shoal (p : Shoal x.hedge.st q a) (h : Holds x a) : Sound x a := by
  refine ⟨h,?_⟩
  obtain ⟨_,_,v⟩ := p.width
  filter_upwards [v,p.allowed.valid] with i v g j
  rw [← (v j).1]
  exact Housed.deg ((a.subset_use _ _).trans g)

lemma sound (p : Ship x q a w d c) : Sound x a :=
  sound_shoal (X.swarm p).toShoal (X.holds p)

lemma buoySound {t : Buoy I K} (p : t.Valid x) : Sound x (t.batch x) :=
  (X.float p).elim fun _ s => X.sound s

lemma exists_ship
    (cl : Clear (D := Unit) x.hedge.st ⟨a,q,w,()⟩)
    (reg : x.hedge.st.Open a.use) (badge : PIT.Badge x.hedge.st a d)
    (wh : White x q) (h : Holds x a) : ∃ c, Ship x q a w d c := by
  let s := x.hedge.st
  let mk : Stamping a := fun i _ => d i
  have good : mk.Valid s := badge.mono fun _ e j => ⟨e.1 j,e.2.1.1,e.2.2⟩
  have t := tendsto_bounded h (.of_forall fun _ => (len _).nonneg _)
  let c := limUnder x.U.f (fun i => len _ (glow x.v.lamp a i)) / X.vol q
  have m := (X.cal.iff (c := c) (cl.shoal X.cal.pad.ge reg) wh good).mpr (by
    dsimp [c]
    rw [div_mul_cancel₀ _ (X.pos wh).ne']
    exact t)
  have mass : Tendsto (fun i => weight x.M a i * s.unit d i) s.U.f (𝓝 c) := by
    refine m.congr' (.of_forall fun i => ?_)
    change _ = weight x.M a i * _
    rw [weight, Finset.sum_mul]
    rfl
  exact ⟨_,⟨cl,reg,badge,bounded_above mass⟩,wh,mass⟩

def rate (q : Qty) : ℝ := X.vol q / Y.vol q

end Geo

namespace Bridge
variable {B : Bight x y}
variable (G : Bridge B) (X : Geo x) (Y : Geo y)
include G

lemma rate_pos (h : White x q) : 0 < X.rate Y q :=
  div_pos (X.pos h) (Y.pos (G.follow.white h))

lemma lengths (i : B.Spot a b) :
    len _ (meal x.U x.v.lamp a) = len _ (meal y.U y.v.lamp b) := by
  rw [← G.left.len_eq, ← G.right.len_eq]
  exact (len _).iso i

theorem ship {i} (p : Ship x q a w d c) (g : G.link a b i) :
    Ship y q b (w ∘ B.g) (d ∘ B.g) (c * X.rate Y q) := by
  obtain ⟨h,r⟩ := G.over (X.sound p) g
  obtain ⟨s,u⟩ := Y.exists_ship (G.follow.clear r p.marked.toClear)
    (G.follow.regular r p.marked.regular)
    (G.follow.badge r p.marked.allowed p.marked.badge)
    (G.follow.white p.white) h
  have e := G.lengths i
  rw [X.worth.price p,Y.worth.price u] at e
  rw [Geo.rate, ← mul_div_assoc, e, mul_div_cancel_right₀ _ (Y.pos u.white).ne']
  exact u

variable {t : Buoy I K}

theorem float (p : Afloat x t c) :
    Afloat y (t.reindex B.g) (c * X.rate Y t.fare) := by
  obtain ⟨_,sp⟩ := G.base _ (X.sound p)
  exact G.ship X Y p (G.has (X.sound p) sp)

include X Y in
theorem valid (p : t.Valid x) : (t.reindex B.g).Valid y := by
  obtain ⟨_,s⟩ := X.float p
  exact ⟨G.follow.focal Y.trim p.focal,Y.holds (G.float X Y s)⟩

include X Y in
/-- Source buoys whose copies have prescribed mass. -/
theorem stores :
    ∃ d, ∀ q, White x q → ∀ c : ℝ, 0 < c →
      ∃ (t : Buoy I K) (c₀ : ℝ), 0 < c₀ ∧ t.fare = q ∧ t.mark = d ∧
        t.Valid x ∧ Afloat x t c₀ ∧ Afloat y (t.reindex B.g) c := by
  obtain ⟨d,e⟩ := X.stores
  refine ⟨d, fun q wh c hp => ?_⟩
  have h := G.rate_pos X Y wh
  obtain ⟨t,rfl,u,v,f⟩ := e q wh _ (div_pos hp h)
  refine ⟨t,_,div_pos hp h,rfl,u,v,f,?_⟩
  have w := G.float X Y f
  rw [div_mul_cancel₀ _ h.ne'] at w
  exact w

end Bridge

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
