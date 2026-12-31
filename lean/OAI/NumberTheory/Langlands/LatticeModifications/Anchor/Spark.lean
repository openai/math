module

public import OAI.NumberTheory.Langlands.LatticeModifications.Offers
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Grant
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Rectangle.Palette
public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial.FilmTube
import OAI.NumberTheory.Langlands.GenericCylinder
import OAI.NumberTheory.Langlands.Sb.SbPairTensor
import OAI.NumberTheory.Langlands.IsoA.MapFlag

/-!
# Two unary leases through a pairing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}
open Filter _root_.Topology
open scoped Ac
variable {U : UFrame I} {v : Viewport U}
variable [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [Serre.Available.{0}]

namespace Anchor

/-- A test at through cost j*d. -/
structure Fire {U : UFrame I} (v : Viewport U) (a : ℝ) where
  d : ℝ
  j : ℝ
  macroWidth : v.Macro
  pos : 0 < d
  mem : j ∈ Set.Ioo 0 a

namespace Fire

variable {a : ℝ} (f : Fire v a)

abbrev heat := f.j * f.d

omit [GenericKit] [Serre.Available] in
lemma hot : 0 < f.heat := mul_pos f.mem.1 f.pos

omit [GenericKit] [Serre.Available] in
lemma up {t : ℝ} (h : t ∈ Set.Ioc 0 f.j) : t ∈ Set.Ioo 0 a :=
  ⟨h.1,h.2.trans_lt f.mem.2⟩

end Fire

/-- A unary jet rental. -/
structure Coal {X : I → Type} (U : UFrame I) (x : Capsule C X) (a : ℝ) where
  lease : Lease x
  cut : ℝ → x.aerial.Tops
  issues : lease.Offers U a cut

namespace Coal

open CategoryTheory.Langlands

variable {X Y : I → Type} {x : Capsule C X} {y : Capsule C Y} {a : ℝ}
  (m : Coal U x a) (n : Coal U y a) (f : Fire v a)

abbrev box := m.lease.box m.issues.valid v f.d f.j

abbrev field := m.lease.field v f.d

abbrev bar (b : ℝ) : x.aerial.Pic v := (x.sound v).tube v.W (m.cut b) f.heat

lemma rate {t : ℝ} (ht : t ∈ Set.Ioo 0 a) :
    (x.sound v).Rate (m.cut t) (m.lease.r t) :=
  (m.issues.jet ht).rank

lemma sold : x.Sold m.issues.valid v (m.field f) f.heat (m.box f) :=
  (m.issues.cleared.paid v f.macroWidth f.pos f.mem).has

lemma grid [U.CI] : Grid (m.box f) (m.bar f) f.j f.d :=
  m.issues.cleared.grid f.macroWidth f.pos f.mem fun _ h => m.issues.jet (f.up h)

variable [∀ i, LocalCore (C i)]

private lemma last : x.aerial.Film v f.heat (m.bar f f.j) :=
  Aerial.film_of_pipe f.hot.le le_rfl ((m.rate f.mem).shows _ _)

lemma film [U.CI] : x.aerial.Film v f.heat (m.box f) :=
  (m.last f).sub (m.grid f).bound

variable [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
   [∀ i, Subsingleton (Eval (C i))]
variable {z : Aerial C} (e : Aerial.Pairing x.aerial y.aerial z)

abbrev coupon (q : Fare) : z.Tops := e.top (m.cut q.1) (n.cut q.2)

abbrev spark : z.Pic v := e.cross v f.heat (m.box f) (n.box f)

omit [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] in
lemma coupon_rate {q : Fare} (hx : q.1 ∈ Set.Ioo 0 a) (hy : q.2 ∈ Set.Ioo 0 a) :
    (z.sound v).Rate (m.coupon n e q) (m.lease.r q.1 * n.lease.r q.2) := by
  apply ((m.rate (v := v) hx).mul (n.rate (v := v) hy)).congr'
  refine Eventually.of_forall fun i => ?_
  change _ = rk (((gen _).iso (e.iso i)).sub ((m.cut q.1 i).tensor (n.cut q.2 i))) / z.unit i
  erw [IsoA.rk_sub,Sb.rk_tensor,e.unit,← div_mul_div_comm]
  rfl

private lemma coupon_tube {q : Fare}
    (hx : q.1 ∈ Set.Ioc 0 f.j) (hy : q.2 ∈ Set.Ioc 0 f.j) :
    (z.sound v).tube v.W (m.coupon n e q) f.heat =
      e.cross v f.heat (m.bar f q.1) (n.bar f q.2) := by
  apply ((m.coupon_rate n e (f.up hx) (f.up hy)).shows _ _).eq
  have h := e.cross_pipe (v := v) f.hot.le le_rfl le_rfl
    ((m.rate (f.up hx)).shows _ _) ((n.rate (f.up hy)).shows _ _)
  rw [add_sub_cancel_right] at h
  exact h
  exact Eventually.of_forall fun _ => rfl

private lemma couples :
    Couples (e.cross v f.heat) (m.bar f f.j) (n.bar f f.j) where
  mono _ _ _ _ h k p q := e.mono ((m.last f).sub p) ((n.last f).sub q) h k
  join _ _ _ p q r := e.sup_left ((m.last f).sub p) ((m.last f).sub q) ((n.last f).sub r)
  left t _ _ p q := (e.lower_left ((m.last f).sub p) ((n.last f).sub q) t).symm
  right t _ _ p q := (e.lower_right ((m.last f).sub p) ((n.last f).sub q) t).symm

variable [U.CI]

lemma coupon_le {q : Fare} (fit : q.Fits f.j) {h} (le : h ≤ (f.j-q.1-q.2)*f.d) :
    (z.sound v).tube v.W (m.coupon n e q) h ≤ m.spark n f e := by
  have hx : q.1 ∈ Set.Ioc 0 f.j := Set.Ioo_subset_Ioc_self fit.left
  have hy : q.2 ∈ Set.Ioc 0 f.j := Set.Ioo_subset_Ioc_self fit.right
  have r := m.coupon_rate (v := v) n e (f.up hx) (f.up hy)
  apply (r.height (v.wide _) le).trans
  rw [show (f.j-q.1-q.2)*f.d = f.heat - (q.1+q.2)*f.d by unfold Fire.heat; ring,
    ← r.lower_tube (v.wide _) (mul_nonneg (add_pos hx.1 hy.1).le f.pos.le),
    m.coupon_tube n f e hx hy]
  exact (m.grid f).pair_lower (n.grid f) (m.couples n f e) hx hy

lemma spark_le {G : Finset Fare} (g : GridSet f.j a G) :
    m.spark n f e ≤ G.sup fun q => (z.sound v).tube v.W (m.coupon n e q) f.heat := by
  refine ((m.grid f).pair_le (n.grid f) (m.couples n f e) f.mem.2 g).trans ?_
  exact Finset.sup_mono_fun fun q h =>
    (m.coupon_tube n f e (g.1 q h).1 (g.1 q h).2.1).ge

lemma spark_sold {Z : I → Type} {c : Capsule C Z}
    (hc : c.Valid U) {e : Aerial.Pairing x.aerial y.aerial c.aerial}
    {D : Set (Σ i, Z i)}
    (r : Capsule.Rectangle x y c U e (m.field f) (n.field f) D) :
    c.Sold hc v D f.heat (m.spark n f e) :=
  r.sell hc f.hot.le (m.film f) (m.sold f) (n.film f) (n.sold f)

end Coal
namespace Printer.Offers

variable {K : LabelKit} {R : RateAtlas K} {a : S.QuakeShape}
variable {b : Banner l a} {g : Stage R p I} {r : Station I l (fun _ => a)}
  {X Y A : Badges}
  {P : Printer b g r X Y}

variable {p₀ : Portico S} {c : b.Centers r.v}

abbrev red (s : P.Offers U) (read : b.Reads p₀) (near : b.Nears U c) :
    Coal U (g.cap r X) b.j where
  lease := g.lease r X (b.left p₀ c)
  cut := P.x (b.left p₀ c)
  issues := s.x read near

abbrev blue (s : P.Offers U) (read : b.Reads p₀) (near : b.Nears U c) :
    Coal U (g.cap r Y) b.j where
  lease := g.lease r Y (b.right p₀ c)
  cut := P.z (b.right p₀ c)
  issues := s.z read near

end Printer.Offers
end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
