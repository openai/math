module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Geo
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Copies
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Renew
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Coincide
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Focal

/-!
# Lending renewal along matched issued flights
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge

open PIT Supply Cube Tide Emission
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K] {I J Z : Type}
variable {x : Lot K I} {y : Lot K J}

abbrev Salary (x : Lot K I) (Z : Type) := Wage x.U x.v.lamp Z

variable [GeneralizedBooleanAlgebra Z]

abbrev Regular (x : Lot K I) (w : Salary x Z) (r : Cuisine.Route x.M) :=
  ∀ m, w.Renews x.hedge.st x.v r m

/-- Data for lending along a bight across a common pose zone. -/
structure Loan (B : Bight x y) (w : Salary x Z) (w' : Salary y Z)
    (r : Cuisine.Route x.M) (zone : Qty → ℚ → Prop) : Prop where
  ne : x.hedge.st.F.Nonempty
  white {q b} : zone q b → White x q
  fit {q b} : zone q b → w.pose q b ∧ w'.pose q b
  valid {n g h} {φ : Flight x.M n} : r.Works g h φ → φ.Valid x.hedge.st g
  step {q b n g h} {φ : Flight x.M n} : r.Works g h φ → zone q b → ∀ v : Vtx n,
    zone (q + level v • g) (b + level v • h)
  finance {q b a u d c a' i} : zone q b → Ship x q a u d c → B.spots a a' i →
    Coincide w w' B.L B.R q b i

namespace Loan

variable {B : Bight x y} {w : Salary x Z} {w' : Salary y Z}
variable {r : Cuisine.Route x.M} {r' : Cuisine.Route y.M} {zone : Qty → ℚ → Prop}
variable [x.U.CI] [y.U.CI]

variable (G : Bridge B) (X : Geo x) (Y : Geo y) (L : Loan B w w' r zone)
variable {n : ℕ} {g : Qty} {h : ℚ} {φ : Flight x.M n} {ψ : Flight y.M n}

include G X L

lemma buoy {b : ℚ} {c c' : ℝ} {t : Buoy I K}
    (ht : t.Valid x) (z : zone t.fare b)
    (f : Afloat x t c) (f' : Afloat y (t.reindex B.g) c')
    (hf : r.Works g h φ) (p : B.Copies φ ψ) :
    Wage.Placed x.hedge.st φ t.mark t.fare c (t.batch x) ∧
    Wage.Placed y.hedge.st ψ (t.mark ∘ B.g) t.fare c' ((t.reindex B.g).batch y) ∧
    (w.Works x.hedge.st x.v g h φ t.fare b (t.batch x) ↔
      w'.Works y.hedge.st y.v g h ψ t.fare b ((t.reindex B.g).batch y)) := by
  have fit := fits_old L.ne p.early ht
  have fit' := fits_right G L.ne p (L.valid hf) ht
  refine ⟨⟨⟨_, f⟩, fit.1, fit.2⟩, ⟨⟨_, f'⟩, fit'.1, fit'.2⟩, ?_⟩
  have sw := swell (L.valid hf) f fit
  obtain ⟨i, hi, e⟩ := p.couple t ht (fun v => X.holds (sw v))
  exact honors_iff G.left G.right i (fun v => L.finance (L.step hf z v) (sw v) (hi v)) e

include Y

/-- A supply of licenses on the right suffices to bid on the left. Only needs
the left half of `B.Escorts r r'`. -/
lemma back
    (esc : Abundance x.U r (fun q b _ f => ∃ g, r'.Works q b g ∧ B.Copies f g))
    (fit : ∀ q b, w.pose q b → zone q b)
    (hy : Regular y w' r') :
    w.Bids x.hedge.st x.v r := by
  intro g h pr d hd A hA
  obtain ⟨n, φ, a, free, ψ, hψ, p⟩ := esc g h pr d hd A hA
  obtain ⟨m, hm⟩ := X.stores
  refine ⟨n, φ, a, free, m, ?_⟩
  intro q b pose c hc
  have z := fit q b pose
  obtain ⟨t, rfl, rfl, ht, f⟩ := hm q (L.white z) c hc
  obtain ⟨l, r, e⟩ := L.buoy G X ht z f (G.float X Y f) ⟨pr, a⟩ p
  exact ⟨_, l, e.mpr (hy _ g h n ψ hψ _ b (L.fit z).2 _ _ r)⟩

lemma forth
    (esc : Abundance y.U r' (fun q b _ g => ∃ f, r.Works q b f ∧ B.Copies f g))
    (fit : ∀ q b, w'.pose q b → zone q b)
    (hx : Regular x w r) :
    w'.Bids y.hedge.st y.v r' := by
  intro g h pr d hd A hA
  obtain ⟨n, ψ, a, free, φ, hφ, p⟩ := esc g h pr d hd A hA
  obtain ⟨m, hm⟩ := G.stores X Y
  refine ⟨n, ψ, a, free, m ∘ B.g, ?_⟩
  intro q b pose c hc
  have z := fit q b pose
  obtain ⟨t, c₀, -, rfl, rfl, ht, f, f'⟩ := hm q (L.white z) c hc
  obtain ⟨l, r, e⟩ := L.buoy G X ht z f f' hφ p
  exact ⟨_, r, e.mp (hx _ g h n φ hφ _ b (L.fit z).1 _ _ l)⟩

lemma iff_regular (esc : B.Escorts r r')
    (fit : ∀ q b, w.pose q b → zone q b)
    (fit' : ∀ q b, w'.pose q b → zone q b)
    (ux : w.Bids x.hedge.st x.v r → Regular x w r)
    (uy : w'.Bids y.hedge.st y.v r' → Regular y w' r') :
    Regular x w r ↔ Regular y w' r' :=
  ⟨fun h => uy (L.forth G X Y esc.2 fit' h), fun h => ux (L.back G X Y esc.1 fit h)⟩

end Loan

/-- Assemble loan from separate solvency + agreement along every spot. -/
lemma loan_of_pass {B : Bight x y} (G : Bridge B) (X : Geo x) (Y : Geo y)
    {w : Salary x Z} {w' : Salary y Z} {r : Cuisine.Route x.M} {zone : Qty → ℚ → Prop}
    (ne : x.hedge.st.F.Nonempty)
    (white : ∀ {q b}, zone q b → White x q)
    (fit : ∀ {q b}, zone q b → w.pose q b ∧ w'.pose q b)
    (valid : ∀ {n g h} {φ : Flight x.M n}, r.Works g h φ → φ.Valid x.hedge.st g)
    (step : ∀ {q b n g h} {φ : Flight x.M n}, r.Works g h φ → zone q b → ∀ v : Vtx n,
      zone (q + level v • g) (b + level v • h))
    (left : ∀ {q b a u d c}, w.pose q b → Ship x q a u d c → w.Full q a)
    (right : ∀ {q b a u d c}, w'.pose q b → Ship y q a u d c → w'.Full q a)
    (pass : ∀ {q b a u d c a' i}, zone q b → Ship x q a u d c → B.spots a a' i →
      (∀ z, Paints B.L B.R i (w.recipe.k q a z) (w'.recipe.k q a' z)) ∧
      Paints B.L B.R i (w.cut q b a) (w'.cut q b a')) :
    Loan B w w' r zone := by
  refine ⟨ne, white, fit, valid, step, ?_⟩
  intro q b a u d c a' i z s p
  exact ⟨left (fit z).1 s, right (fit z).2 (G.ship X Y s (G.has (X.sound s) p)),
    (pass z s p).1, (pass z s p).2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge
