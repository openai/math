module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Score
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Winner
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Flag
import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Lantern

/-!
# The finishing ray supplies an interior prediction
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

open Plinth Station

variable {k : ℕ} {a : Badge}
  {N : Plinth r.v k} {G : N.Grille} {z : S.clock.Osc → ℝ}
  {X : Role U r} {b : Audio f C P v} {q : Teeth S I} {s t : Tint} {g R' H : ℝ}
  {o : X.Pearls f t} (j : X.Jewelry b t o)

lemma clarion (T : Kiosk U X.A a G v.width z)
    (ends : f.Ends.{u} l) (ok : S.OkLie)
    (visit : X.Visit N) (w : Tempo r U N X.A a)
    (gp : 0 < g) (step : s = t + Pi.single a g)
    {E} (rp : 0 < R') (hp : 0 < H) (high : H ≤ E) (short : E < R'*g)
    {d} (hd : X.Resides N d) {n} (hn : Toothy U q n) :
    ∃ top, X.hit b N s top d (G.arm (rush r v.width a) n R') E ∧
      ∀ᶠ i in U.f, crop (v.width i * H) (top i) ≤
        (bells visit.slots T q).tape j H i := by
  -- Choose a single far purchase for the arm, including a rewire witness.
  have one : ∀ᶠ i in U.f, ∃ top,
      crop (v.width i * H) top ≤ (bells visit.slots T q).tape j H i ∧
        ∃ j₀, top = j.peel E i ((T.pass i j₀ (n i)).seat visit.slots) ∧
        ∃ c', Rim r X.A i c' ∧ ∀ a ∈ X.A,
          (Offset.adel (d.offset i a))⁻¹ • d.label i =
            (Offset.adel (c' a))⁻¹ • T.net.label i j₀ := by
    filter_upwards [hd, hn, v.wide E, rewire visit.slots w.fast T.net le_rfl X.valid.flight]
    rintro i ⟨hd, ha⟩ ht wide rel
    obtain ⟨j₀, -, re⟩ := rel _ hd _ ha ⟨0, r.mixes_pos ..⟩
    refine ⟨_, ?_, j₀, rfl, re⟩
    erw [Jewelry.peel, crop_gen wide (mul_nonneg (v.width_pos i).le hp.le)
      (mul_le_mul_of_nonneg_left high (v.width_pos i).le)]
    let ticket : T.Labels q i := (j₀, fun u => ⟨_, ht u⟩)
    exact Finset.le_sup (f := (bells visit.slots T q).roll j H i) (Finset.mem_univ ticket)
  obtain ⟨top, ht⟩ := U.eventually_exists.mp one
  refine ⟨top, ?_, ht.mono fun _ h => h.1⟩
  obtain ⟨m, hm⟩ := T.tier
  intro ε he
  filter_upwards [hm, ht, via_peel j ends ok visit.slots visit.active w
    gp step rp (hp.trans_le high) short m he]
  rintro i tier ⟨-, j₀, tp, c', hr, hc⟩ cost x ⟨hk, ex, dx, ray⟩
  let p := T.pass i j₀ (n i)
  have retune : Retune X.A x (p.sock visit.slots (x.pair ⟨_,hk⟩) c') :=
    Plays.retune visit.slots x p.lab c' (fun a h => by rw [ex, dx, T.lab]; exact hc _ h)
  change _ ∈ G.ray _ i _ _ at ray
  rw [T.ray i j₀] at ray
  rw [retune.ring b s E, tp]
  exact cost p (tier _ _) c' hr _ ray

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

lemma clarion_snug (T : Kiosk U X.A a G v.width z)
    (ends : f.Ends.{u} l) (ok : S.OkLie)
    (visit : X.Visit N) (w : Tempo r U N X.A a)
    {η} (live : Live f U N v.width z η G)
    (step : s = t + Pi.single a g)
    {A} (hq : GoodTeeth r U a q A)
    {m h} (hz : ∀ i, m ≤ z i)
    (lag : ClarionLag (Fintype.card S.clock.Osc) η m g h H A) :
    X.snug b s ((bells visit.slots T q).tape j H) (N.jobs r X.A v.width z) h := by
  refine lag_climb live ok visit (.of_forall (fun i => w.rush_mem (v.width_pos i)))
    (hq.size (.of_forall v.width_pos)) hz lag (fun d hd n hn => ?_)
  have hp := lag.center.trans lag.buffer
  have p := hp.trans lag.far
  exact clarion j T ends ok visit w lag.gap step (mul_pos lag.rate p) hp
    (le_add_of_nonneg_right p.le) lag.span hd hn

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
