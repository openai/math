module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.PearlCut
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Ringer

/-!
# Selling at the finish
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U}

variable {X : Role U r} {k : ℕ} {N : Plinth r.v k} {a : Badge}
  {s t : Tint} {g : ℝ} {b : Audio f C P v}

lemma via_peel {o : X.Pearls f t} (j : X.Jewelry b t o)
    (ends : f.Ends.{u} l) (ok : S.OkLie)
    (e : Plays X.A k) (active : X.active) (w : Tempo r U N X.A a)
    (gp : 0 < g) (step : s = t + Pi.single a g)
    {R h} (rp : 0 < R) (hp : 0 < h) (short : h < R*g) (n) {ε} (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ m : Pass N i, m.Tier n → ∀ d, Rim r X.A i d →
      ∀ x ∈ m.band (R • rush r v.width a i),
        gap ((X.play b s).item v i (m.sock e x d) h)
            (j.peel h i (m.seat e)) ≤ ε * (v.width i * (X.play b s).mass i) := by
  filter_upwards [j.holds hp n (div_pos (mul_pos (half_pos he) (X.factor_pos s)) (X.factor_pos t)),
    finishLine b ends ok e active w gp step rp hp short n (half_pos he)] with
      i hi hfinish m hm d hd x hx
  refine (gap_triangle _ ((X.play b t).item v i (m.sock e m.pair d) h) _).trans
    ((add_le_add (hfinish m hm d hd x hx _ (m.here _))
      (hi _ (Pass.seatTier e hm) d hd)).trans_eq ?_)
  rw [mass_eq, mass_eq]
  have := X.factor_pos t
  field_simp
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
