module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Envelope

/-!
# Waking a width test

The fee is the full vertical contribution to a peak stance, with
aperture and width carried separately. This is *before* Rees descent:
test any ordinary marker and auxiliary at the upper reader itself.

A pulse relation is parameterized by two reals: amount of the
exceptional fee, and amount of constant fee. Which actual fees
achieve the given values is geometry's responsibility. Consequences:
* whenever pricing alone allows moving from a pose to another by
  lowering the exceptional fee, there is upper passage by the identity
  and only the exceptional cost may be lost;
* when raising instead and paying the full constant cost from a
  preexisting surcharge, there's passage again and one retains at
  least the exceptional cost.

No claim here about availability of pulses, live poses, etc.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open Peak PIT Supply Wall Filter
open scoped Topology Ac

/-- Plain singleton with a swarm and a specific mass. -/
def Leaf {I : Type} {M : Machine I} (s : Station I) (w : Qty) (q : Batch M.N)
    (t : ℝ) : Prop :=
  Swarm s w q ∧
    ∃ A m, ∃ (E : Battery M), q = .word A E ∧ OrdMark s w A m ∧
      Tendsto (fun i => (M.bench i).rank (E i) * s.unit m i) s.U.f (𝓝 t)

variable {r : Wall.Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}

structure Pose (v : Arena S B) (w : Qty) (j : ℚ)
    (e : Entry v.Years v.Yaw) : Prop where
  live : v.head.Live e
  width : e.width = w
  aperture : e.yaw.1 = Sway.const _ j

variable (v : Arena S B)
  (P : Passage v.machine v.Yaw) (R : Reader v.machine v.Yaw)

/-- All earnings at this stance. -/
def Total (w : Qty) (j : ℚ) (b : ℝ) : Prop :=
  ∀ {q t}, Leaf v.st w q t → ∀ {e}, Pose v w j e → len _ (R.obj ⟨q,e⟩) = t*b

/-- There's passage and guaranteed income even after imposing the second fee. -/
def Wakes (w : Qty) (j : ℚ) (f g : v.m.Q.Yaw) (d : ℝ) : Prop :=
  ∀ {q t}, Leaf v.st w q t → ∀ {e e'}, Pose v w j e → Pose v w j e' →
    e.yaw.2 = f → e'.yaw.2 = g →
    P.pass false ⟨q,e⟩ ⟨q,e'⟩ (MX.id _ _) ∧ t*d ≤ (len _).rk (R.map ⟨q,e⟩ ⟨q,e'⟩ (MX.id _ _))

structure Tempo (w : Qty) (j : ℚ) (b : ℝ)
    (pulse : ℝ → ℝ → v.m.Q.Yaw → Prop)
    (depth : ℝ) (exc : ℝ → ℝ) : Prop where
  loose {z t u f g} :
    pulse z u f → pulse t u g → t ≤ z → Wakes v P R w j f g (b - exc z)
  tight {z t u u' f g} :
    pulse z u f → pulse t u' g → z ≤ t → u - u' = (t-z)*depth →
      Wakes v P R w j f g (exc z)

/-- Duty form for narrow activation. Only asks rank claims for
the actual horizontal poses and a vertical bump of one width d. -/
structure Duty (earn : Qty → ℚ → ℚ → ℝ) (ray : ℚ → v.m.Q.Yaw)
    (plus : v.m.Q.Yaw) (d : ℚ) : Prop where
  total (w j) : Total v R w j (earn w j 0)
  loose (w j) {s t} : t ≤ s → Wakes v P R w j (ray s) (ray t) (earn w j s)
  bump (w j s) : Wakes v P R w j (ray (s - d) + plus) (ray s)
    (earn w j 0 - earn w j (s - d))

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon
