module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Runout
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Bells

/-!
# Sticker weights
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

open Aerial

variable {k : ℕ} {a : Badge}
  {N : Plinth r.v k} {G : N.Grille} {β : I → ℝ} {z : S.clock.Osc → ℝ}
  {X : Role U r} {b : Audio f C P v} {s : Tint} {o : X.Pearls f s}

lemma Jewelry.stake (j : X.Jewelry b s o)
    (e : Plays X.A k) (w : Tempo r U N X.A a) :
    Tendsto (fun i => X.cash b s i / (X.aerial b).unit i / stake r a i)
      U.f (𝓝 (X.rate * X.factor s)) :=
  (j.counts e w.fast).congr (fun i => by
    rw [Glass.stake, div_div_eq_mul_div]
    change _ * (∏ j, stride r a i j) = _
    ring)

omit [GenericKit.{0}] [VelocityKit.{0}] in
def bells (e : Plays X.A k) (T : Kiosk U X.A a G β z) (q : Teeth S I) :
    X.Bells (T.Labels q) (N.jobs r X.A β z) where
  dust := T.dust q
  x _ j := (T.token j).seat e
  tier := T.tier.imp (fun _ h => h.mono (fun _ g _ => Pass.seatTier e (g _ _)))
  live := .of_forall fun _ j hj _ =>
    Pass.job e (T.rooted _ _ _) (T.real j hj) ((T.token j).here _)

variable (T : Kiosk U X.A a G β z)

lemma Jewelry.sample (j : X.Jewelry b s o) (e : Plays X.A k) (w : Tempo r U N X.A a)
    {q : Teeth S I} {c} (hq : GoodTeeth r U a q c) :
    Sample U (T.Labels q) (X.cash b s) (X.aerial b).unit (bells e T q).dust
      ((X.rate * N.area * X.factor s) * c ^ Fintype.card S.clock.Osc) := by
  have multiply (n : I → ℕ) {a'}
      (h : Tendsto (fun i => n i * Glass.stake r a i) U.f (𝓝 a')) :
      Tendsto (fun i => n i * X.cash b s i / (X.aerial b).unit i)
        U.f (𝓝 (a' * (X.rate * X.factor s))) :=
    (h.mul (j.stake e w)).congr fun i => by
      have := w.stake_pos i
      field_simp
  refine ⟨fun i => (X.cash_pos ..).le, ?_, ?_⟩
  · rw [show X.rate * N.area * X.factor s * c ^ Fintype.card S.clock.Osc =
        N.area * c ^ Fintype.card S.clock.Osc * (X.rate * X.factor s) by ring]
    exact multiply _ (T.count hq)
  · rw [← zero_mul (X.rate * X.factor s)]
    exact multiply _ (T.lapse hq)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
