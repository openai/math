module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Edition
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Heat
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Refine

/-!
# Validity and adequacy of chamber prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Lab

namespace Ordnance

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type}

/-- Prices apply on the entire basis above the heater. -/
def Edition.Sends (E : A.Edition σ) (H : A.Heat) : Prop :=
  ∀ {O} (X : A.Cell O), H.On X → E.ok X

lemma chamber_sends (d : Dial S σ) (H : A.Heat) : (A.chamber d).Sends H :=
  fun _ _ => True.intro

lemma chamber_valid (b : A.Body) {d : Dial S σ} (v : d.Valid) :
    (A.chamber d).Valid where
  nonempty := v.nonempty
  up _ _ := True.intro
  pull f _ w := b.pull_hrz f _
  weak {_ X} _ w hw := by
    by_cases z : w = 0
    · rw [z,map_zero]
      exact X.farm.special.gd.weak.zero_mem
    exact b.width X (v.valide hw z)
  mounts {_ X} _ := by
    obtain ⟨w,hv,u,hu⟩ := v.reaches
    obtain ⟨f,-,k⟩ := b.access X
    obtain ⟨ε,-,hp⟩ := k hv
    refine ⟨u, ?_, ε • f, ?_⟩
    · change RealCoeff.Rational (X.farm.hrz (d.width u))
      rw [hu]
      exact Special.rational_hrz _ _ (b.pos X)
    · change X.farm.hrz (d.width u) - _ ∈ _
      rw [hu,map_smul]
      exact hp

section
variable {E : A.Edition σ} [Finite σ]

lemma Edition.Valid.healthy (v : E.Valid) (b : A.Body) {O} {X : A.Cell O}
    (ok : E.ok X) : (E.q X).Healthy where
  nonempty := v.nonempty
  good := (b.day X).good
  rows := (b.day X).rows
  weak hw := v.weak ok _ hw
  access := (v.mounts ok).access (v.weak ok)

lemma Edition.Valid.beacon (v : E.Valid) (b : A.Body) {O} {X : A.Cell O}
    (ok : E.ok X) :
    ∃ L : ELine X.farm.special.gd,
      EPicR.cls L ∈ X.farm.special.gd.positive ∧ EPicR.cls L ∈ (E.q X).H.range :=
  (v.mounts ok).beacon (v.healthy b ok)

end

/-! Maps between counters of cells. -/
variable {τ : Type}
namespace Edition
variable {O P : Layer S} {E : A.Edition σ} {F : A.Edition τ}
  {X : A.Cell O} {Y : A.Cell P}

def token (E : A.Edition σ) (F : A.Edition τ)
    (g : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) (a : X.Arrow Y) :
    (E.q X).Map (F.q Y) :=
  ⟨g,a.transplant.fee⟩

variable [Finite σ]

lemma Into.token_price (v : E.Valid) {g} (i : E.Into F g)
    (x : E.ok X) (y : F.ok Y) (a : X.Arrow Y) (w) :
    F.price Y (rx g w) = EPicR.pull a.transplant.map (E.price X w) :=
  (i.eq (v.up x a) y _).trans (v.pull a x w).symm

lemma Into.token_good (b : A.Body) (v : E.Valid) {g} (i : E.Into F g)
    (x : E.ok X) (y : F.ok Y) (a : X.Arrow Y) : (E.token F g a).Good :=
  Counter.Map.good_transplant (b.day Y).sees (fun _ hw => i.nonneg hw) (b.ok a) rfl
    (i.token_price v x y a)

lemma Into.token_lit {g} (i : E.Into F g) (a : X.Arrow Y) : (E.token F g a).Lit :=
  fun _ hw => i.lit hw

lemma Valid.active (v : E.Valid) (b : A.Body) {U : A.Rig} (ok : E.ok U.cell) :
    E.chart.shelf.Active U :=
  ⟨ok, v.healthy b ok⟩

end Edition

variable [Finite σ] {d : Dial S σ}
lemma chamber_active (b : A.Body) (h : d.Valid) (X : A.Rig) :
    (A.alcove d).shelf.Active X :=
  (chamber_valid b h).active b True.intro

end Ordnance

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
