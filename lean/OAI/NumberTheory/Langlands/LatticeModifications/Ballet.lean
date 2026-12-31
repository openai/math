module

public import OAI.NumberTheory.Langlands.DG.Graph.Carriage
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread.Renderer

/-! # The wire rehearsal -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG Bench Thread Filter
open scoped Ac

variable {I : Type} {U : UFrame I} {B : I → Bench} {G : Graph} {M : Type}

/-- Raw ambient rehearsal for the seeds. -/
structure Ballet (r : G.Carriage (thread U B)) (test : M → M → Type)
    (live : G.Obj → M → Prop) where
  base : ∀ i, (B i).S.Region
  w : ∀ x n, live x n → thread U B
  step (x a n l k) : IsoA (w x n l ⊗ₒ a) (w (r.sit x a) n k)
  edge {x y} (e : G.edge x y) (n l k) : Arr (w x n l) (w y n k)
  ray (x) {m n} (u : test m n) (l k) : Arr (w x m l) (w x n k)

namespace Ballet
variable {r : G.Carriage (thread U B)} {test : M → M → Type}
  {live : G.Obj → M → Prop} (p : Ballet r test live)

abbrev region : (rooms U B).Region := U.cls p.base

structure Sound : Prop where
  bank : (rooms U B).Bank p.region
  sat (x a n) : live x n ↔ live (r.sit x a) n
  edge {x y} (e : G.edge x y) :
    ∃ t, (rooms U B).Tiny (U.cls t) ∧ ∀ n l k, Supported t (p.edge e n l k)
  ray (x) {m n} (u : test m n) (l k) :
    Supported (fun i => (p.base i)ᶜ) (p.ray x u l k)
  swap {x y} (e : G.edge x y) (a n l k h g) :
    ∀ᶠ i in U.f,
    right (p.edge e n l k) a i ≫ₐ wire (p.step y a n k g).hom i =
      wire (p.step x a n l h).hom i ≫ₐ p.edge (r.edge e a) n h g i
  natural (x a) {m n} (u : test m n) (l k h g) :
    ∀ᶠ i in U.f,
    right (p.ray x u l k) a i ≫ₐ wire (p.step x a n k g).hom i =
      wire (p.step x a m l h).hom i ≫ₐ p.ray _ u h g i
  push (x) {a b} (f : Mor a b) (n l h g) :
    ∀ᶠ i in U.f,
    left _ (wire f) i ≫ₐ wire (p.step x b n l g).hom i =
      wire (p.step x a n l h).hom i ≫ₐ p.edge (r.push x f) n h g i
  out (x a) (f : Arr a (tUnit _)) : Supported p.base f →
    ∃ e : G.edge (r.sit x a) x, ∀ n h l, ∀ᶠ i in U.f,
      left _ f i ≫ₐ wire (tRUnit _).hom i =
        wire (p.step x a n l h).hom i ≫ₐ p.edge e n h l i
  enter (x a) (f : Arr (tUnit _) a) : Supported p.base f →
    ∃ e : G.edge x (r.sit x a), ∀ n l h, ∀ᶠ i in U.f,
      left _ f i ≫ₐ wire (p.step x a n l h).hom i =
        wire (tRUnit _).hom i ≫ₐ p.edge e n l h i

end Ballet
end OAI.NumberTheory.Langlands.LatticeModifications
