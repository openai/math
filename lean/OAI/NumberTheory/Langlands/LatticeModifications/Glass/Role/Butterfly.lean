module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Amber
public import OAI.NumberTheory.Langlands.LatticeModifications.Slow

/-!
# When a letter is passive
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

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

variable {X : Role U r} {b : Audio f C P v} {h : ℝ}

def Drifts (b : Audio f C P v) (e : Plays X.A k)
    (N : Plinth r.v k) (h : ℝ) (n : ℕ) (ray : Distance S I) :=
  ∀ ε > 0, On N U n fun i m =>
    ∀ x ∈ m.band (ray i), ∀ y ∈ m.band (ray i), ∀ d, Rim r X.A i d →
      gap (X.bead b e 0 h m x d) (X.bead b e 0 h m y d) ≤ ε * (v.width i * X.cent b i)

omit [GenericKit.{0}] [VelocityKit.{0}] in
lemma cube_rim {A} {i d} (c : Cube r A i d) : Rim r A i d :=
  fun j hj => (S.chartAt (r.x j).style).cube_mono (Chip.side_le_rim ..) (c j hj)

lemma Amber.burns (d : Amber X b 0) {e : Plays X.A k} {ray n}
    (drift : Drifts b e N h n ray) (hp : 0 < h) :
    Burns (d.wax e N) e 0 h n ray where
  wax := by
    intro ε he
    filter_upwards [drift _ (half_pos he), d.g.holds hp n (half_pos he)]
      with i hi hold m hm x hx a ha
    specialize hold _ (Pass.seatTier e hm) a ha
    refine (gap_triangle _ (X.bead b e 0 h m m.pair a) _).trans ?_
    refine (add_le_add (hi m hm x hx _ (m.here _) _ ha) hold).trans ?_
    rw [play_zero]
    unfold cent
    exact le_of_eq (by ring)
  matchPoint := by
    intro ε he
    obtain ⟨δ, dp, pay⟩ := d.earn_here (N := N) e hp.le n ε he
    obtain ⟨_, _, br⟩ := X.bead_rate (N := N) b e 0 hp.le
    refine ⟨δ/2, half_pos dp, ?_⟩
    filter_upwards [pay, drift _ (half_pos dp), br] with i pay drift br m hm x hx f hf
    apply pay m hm f
    rintro _ ⟨a, ha, rfl⟩
    refine (f.gap (br m _ _).killed (br m x a).killed).trans ?_
    refine (add_le_add (hf _ ⟨a, ha, rfl⟩) (mul_le_mul_of_nonneg_left
      (drift m hm _ (m.here _) _ hx a (cube_rim ha)) f.nonneg)).trans ?_
    exact le_of_eq (by ring)

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))]

lemma drift_plain [U.CI] {A : Badges} {j : Badge}
    (v' : r.Valid U {j})
    (e : Plays (plain v').A k)
    (slow : f.SlowService.{u} l) (ok : S.OkLie)
    (slot : Plays A k) (valid : r.Valid U A)
    (w : Tempo r U N A a) (mem : j ∈ A) (ne : j ≠ a)
    {R : ℝ} (rp : 0 < R) (hp : 0 < h) (n) :
    Drifts (X := plain v') b e N h n (R • rush r v.width a) := by
  obtain ⟨n', court⟩ := Station.court_of_tier v'.flight ok n
  have contact := slow U b.vox b.has r A k a j slot valid w.fast mem ne
    (f.gears S.chassis) P ((h+1)/R)
  have step : h < R*((h+1)/R) := by
    rw [mul_div_cancel₀ _ rp.ne']
    exact lt_add_one _
  intro ε he
  filter_upwards [contact R h rp hp step n' ε he, v.wide h, court] with
    i dh wh co m hm x hx y hy d hd
  have sub := m.anti (w.ray_nonneg (v.width_pos i) rp.le)
  have gap := dh _ _ (v.width_pos i) wh _ m.loupe _ w.accept m.clear e.index
    (m.sock e x d) (m.sock e y d)
    (co _ (Pass.tier e hm (sub hx) d) hd)
    (co _ (Pass.tier e hm (sub hy) d) hd)
    (funext fun _ => (e.label x _ _ _).trans (e.label y _ _ _).symm) rfl
    (Pass.rides e hx _) (Pass.rides e hy _)
  have echo (w) : (plain v').bead b e 0 h m w d =
      ((plain v').real b).item v i (m.sock e w d) h :=
    eq_of_heq (by
      suffices ∀ c, c = (plain v').real b →
          HEq (c.item v i (m.sock e w d) h)
            (((plain v').real b).item v i (m.sock e w d) h) from this _ (play_zero ..)
      rintro _ rfl; rfl)
  rw [echo, echo]
  exact gap

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
