module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Clinic

/-!
# Positive-mass upper bound

Additional solver for Timing (clipping depths out to infinity *even within*
each inner epoch). Controls the mass in any center displacement by rent.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Supply KH

open Set

/-- Tangent profile through depth coupons: monotone, exact price,
clipped length per width bounded by rent, and exact lowering identity. -/
structure IsContour {α : Type*} [Lattice α] [OrderBot α] [Ranked α] [Lowers α]
    (D : ℕ+ → ℝ) (R : ℝ → ℝ) (b : ℝ) (Δ : ℕ+ → ℝ → α) : Prop where
  pos (n) : 0 < D n
  cont : Continuous R
  mono {n m} : D n ≤ D m → ∀ y ∈ Icc 0 b, Δ n y ≤ Δ m y
  price (n) (y) : y ∈ Icc 0 b → rk (Δ n y) = D n * ∫ t in (0:ℝ)..y, R t
  clipnorm (n) (y) : y ∈ Ioc 0 b → ∀ d, 0 ≤ d → clip (Δ n y) ⊥ d ≤ d * R y
  lowering (n) (y) : y ∈ Icc 0 b →
    ∀ r ∈ Icc 0 y, lower (r * D n) (Δ n y) = Δ n (y-r)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}

/-- The displacement really forms the envelope (without relying on the
default value in its definition in case of nonexistence). -/
abbrev Formed (w : Dose o l) (P : Province l) (j : ℕ)
    (h : w.cap.Valid w.U) (v : Viewport w.U) (e : P.O.Fee) : Prop :=
  (w.cap.book h v).book.surface.Forms (KH.displacement P j h v e)
    ((Terrain.land w.T w.t w.z).Home w.U w.A)
    (fun y => Filter.limUnder y.f (fun z => e (P.loc j z.2)))

structure TangentKit (o : Outpost B) {l : S.Scope o.p} (D : Daylight S)
    (H : Legend.Patch l) : Prop where
  profile {g : Rise l Unit} {a : District g} {P : Province l} {u : Gallery P}
      {K f j q b} {w : Dose o l} :
    a.Sound D H → a.Shows H u → Tested a K f j q b w →
    ∀ (h : w.cap.Valid w.U) (v : Viewport w.U), (∀ i, v.width i = 1) →
      IsContour (fun n => (a.site u n).D) (fun x => w.wage a x w.t) b
        (fun n y => KH.displacement P j h v (y • (a.site u n).e))
  forms {g : Rise l Unit} {a : District g} {P : Province l} {u : Gallery P}
      {K f j q b} {w : Dose o l} :
    a.Sound D H → a.Shows H u → Tested a K f j q b w →
    ∀ (h : w.cap.Valid w.U) (v : Viewport w.U), (∀ i, v.width i = 1) →
      ∀ n (x : ℝ), 0 ≤ x → Formed w P j h v (x • (a.site u n).e)

/-- Rent bound on clipped length. -/
theorem TangentKit.clipnorm
    {D : Daylight S} {H : Legend.Patch l} (kit : TangentKit o D H)
    {g : Rise l Unit} {a : District g} {P : Province l} {u : Gallery P}
      {K f j q b} {w : Dose o l} :
    a.Sound D H → a.Shows H u → Tested a K f j q b w →
    ∀ (h : w.cap.Valid w.U) (v : Viewport w.U), (∀ i, v.width i = 1) →
      ∀ n d, 0 ≤ d →
        clip (KH.displacement P j h v ((b : ℝ) • (a.site u n).e)) ⊥ d ≤
          d * w.wage a b w.t := by
  intro snd gallery test h v width n
  exact (kit.profile snd gallery test h v width).clipnorm n _ ⟨by exact_mod_cast test.pos,le_rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
