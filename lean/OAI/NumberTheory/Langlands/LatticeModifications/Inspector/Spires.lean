module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Vernal
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Stay

/-!
# Vertical era vacancy monotonicity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

open KH Supply PIT Emission Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac
set_option autoImplicit false
attribute [local instance] Podium.minusQ

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {I : Type} {U : UFrame I}

open Emolument Filigree

variable {y : ℕ → S.QuakeShape}

open Theatre

variable {T : Theatre h U y} {e : T.Exposure} {P : Province l}

/-- Actual pose prices on all badges. -/
abbrev Rate (T : Theatre h U y) :=
  ∀ A, I → T.t.poses A → ℝ

/-- Pages earning these prices on the unary slot. -/
def Earned (e : T.Exposure) (P : Province l) (r : Rate T)
    (c : (e.vigil P).Copy) : Prop :=
  let v := e.vigil P
  ∀ᶠ i in U.f, ∀ A, v.ok i A → A.slots = {T.j} →
    (Emolument.field (v.year i) v.k v.a.T v.fuel A (r A)).Envelope (c (v.year i) A)

def Rises (e : T.Exposure) (P : Province l) (r : ℕ+ → Rate T)
    (c : ℕ+ → (e.vigil P).Copy) : Prop :=
  (∀ n, Earned e P (r n) (c n)) ∧
  ∀ A, A.slots = {T.j} → Monotone fun n => r n A

private lemma compare {i : I} {r r' : Rate T} {A}
    {c c' : (e.vigil P).Strip A} (le : r A ≤ r' A)
    (u : let v := e.vigil P; (Emolument.field (v.year i) v.k v.a.T v.fuel A (r A)).Envelope c)
    (u' : let v := e.vigil P; (Emolument.field (v.year i) v.k v.a.T v.fuel A (r' A)).Envelope c')
    (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ j in ((e.vigil P).year i).f, gap (c j) (c' j) ≤ ε * (e.vigil P).dA A j := by
  refine u.least (Offers.Refines.covers ?_ u'.covers) ε ep
  intro t δ d
  refine ⟨t,.of_forall fun j x xh => ⟨x,xh, le_trans (b:=0) ?_ ?_⟩⟩
  · exact gap_nonpos.mpr (inf_le_inf le_rfl (Depths.K_mono (le j x) _))
  · exact mul_nonneg d.le (Emolument.Micro.mass_pos _ _).le

lemma Earned.under
    (setup : T.SetUp) (slots : T.f.slots = {T.j}) (auth : (e.vigil P).Authorized)
    {r r' : Rate T} {c c' : (e.vigil P).Copy}
    (earn : Earned e P r c) (earn' : Earned e P r' c')
    (le : ∀ A : Badges, A.slots = {T.j} → r A ≤ r' A)
    (x : Qty) (d : ℝ) :
    T.Under x (vacancy (e.vigil P) d c) (vacancy (e.vigil P) d c') := by
  intro A n mark ε ep
  let v := e.vigil P
  refine e.shot.epoch.eventually_iff.mpr ?_
  have recs := (setup.stay.tier mark).load.receipts setup.stay.valid
  filter_upwards [auth.seen _ _ _ mark, earn, earn', recs, e.shot.epoch.fixed]
    with i see a b recpt fix
  have ok := see.1.enrolled
  have sl := (recpt.slots mark.white).trans slots
  filter_upwards [compare (e := e) (P := P) (le _ sl) (a _ ok sl) (b _ ok sl) ε ep,
    recpt.fixed, fix] with j cmp ij fx
  rw [ij]
  have eq : v.year j = v.year i := fx
  let B₀ := (A i).pay
  have aux (w : Sigils) (he : shade (v.a.back j) B₀ = w)
      (wd : (Cloud.normalize d : ℝ) ≤ (v.gear j).c.W) :
      gap (he ▸ pane v _ c j B₀ wd : m.PassCut (Cloud.normalize d) (B.wire S w))
        (he ▸ pane v _ c' j B₀ wd) ≤ ε * T.t.unit B.gears w := by
    subst w
    unfold pane
    rw [eq]
    change _ ≤ ε * T.t.unit (B.fuel S).gears _
    rw [h.fuel]
    exact (Mor.gap_pull ..).trans cmp
  by_cases al : Aligns v d j (A i)
  · unfold vacancy
    rw [dite_eq_left al, dite_eq_left al]
    exact aux _ al.1 al.2
  · unfold vacancy
    rw [dite_eq_right al,dite_eq_right al]
    exact (gap_nonpos.mpr le_rfl).trans (mul_nonneg ep.le (Terrain.unit_pos ..).le)

namespace Theatre.Script

variable {G : Legend.Patch l} {g : Rise l Unit} {a : District g}
    {z : ℚ} (s : Theatre.Script e G a z)

abbrev prices (n : ℕ+) : Rate T :=
  fun _ _ x => s.toShow.fee z n (s.vigil.G.loc x)

lemma rises (pin : Pinned g T.t T.j) {M} {c : Coffer g M} (cut : a.Cut c)
    (hz : 0 ≤ z) : Rises e s.P s.prices s.pages := by
  constructor
  · exact fun n => (s.ready n).mono fun _ q A ok _ => (q A ok).genuine
  · intro A sl j k le i x
    exact mul_le_mul_of_nonneg_left
      (s.shows.reads_mono pin le x (by rw [sl]; exact Finset.mem_singleton_self _) cut)
      (Rat.cast_nonneg.mpr hz)

end Theatre.Script
end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
