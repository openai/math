module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Pearl
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Tempo
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Art

/-!
# Finish-line contact on a ticket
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
  {s t : Tint} {g : ℝ} (b : Audio f C P v)

private lemma tipped (e : s = t + Pi.single a g) :
    (X.d.capsule ((r.tip (-s)).tip (Pi.single a g)) b.vox
      (f.gears S.chassis) P X.A X.t).cut = (X.play b t).cut := by
  have h : (r.tip (-s)).tip (Pi.single a g) = r.tip (-t) := by
    rw [Station.tip_tip, e, neg_add, add_assoc, neg_add_cancel, add_zero]
  exact eq_of_heq ((show ∀ r', r' = r.tip (-t) → HEq
    (X.d.capsule r' b.vox (f.gears S.chassis) P X.A X.t).cut (X.play b t).cut from by
      rintro _ rfl; rfl) _ h)

lemma finishLine (ends : f.Ends.{u} l) (ok : S.OkLie)
    (e : Plays X.A k) (active : X.active) (w : Tempo r U N X.A a)
    (gp : 0 < g) (step : s = t + Pi.single a g)
    {R h} (rp : 0 < R) (hp : 0 < h) (short : h < R*g) (n) {ε} (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ m : Pass N i, m.Tier n → ∀ d, Rim r X.A i d →
      ∀ x ∈ m.band (R • rush r v.width a i), ∀ y ∈ m.band (R • rush r v.width a i),
        gap ((X.play b s).item v i (m.sock e x d) h)
          ((X.play b t).item v i (m.sock e y d) h) ≤
          ε * (v.width i * (X.play b s).mass i) := by
  obtain ⟨n', court⟩ := Station.court_of_tier w.flight ok n
  have result := ends U b.vox b.has (r.tip (-s)) _ k a e (X.valid.tip _) w.fast
    X.d (f.gears S.chassis) P X.t (X.active_tip s active) g gp
  rw [tipped b step] at result
  filter_upwards [v.wide h, court, result R h rp hp short n' ε he] with
    i wh co dh m hm d hd x hx y hy
  have sub := m.anti (w.ray_nonneg (v.width_pos i) rp.le)
  exact dh _ _ (v.width_pos i) wh _ m.loupe _ w.accept m.clear e.index
    (m.sock e x d) (m.sock e y d)
    (co _ (Pass.tier e hm (sub hx) d) hd)
    (co _ (Pass.tier e hm (sub hy) d) hd)
    (funext fun _ => (e.label x _ _ _).trans (e.label y _ _ _).symm) rfl
    (Pass.rides e hx _) (Pass.rides e hy _)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
