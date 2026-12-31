module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Leaf
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.Display
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Cash.Light
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Slices
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.WarmReflect
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Reports

/-!
# Full-length settlement

A wheel payment (light in gear cash) settles the full length
cost on display. Settlements on slices settle the annual
claim. Area need not be globally bounded below.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian Peak
open scoped Ac _root_.Topology

variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

section
variable (r h)

set_option backward.isDefEq.respectTransparency.types false in
def Settled {X : Battery M} (m : I → Marker) (a b : ∀ i, (L i).Cut (X i)) : Prop :=
  ∃ P D, h.Shows r.U P a ∧ h.Shows r.U D b ∧ (h.cash r m).Light P D

variable {r h} {m : I → Marker} {X : Battery M} {a b : ∀ i, (L i).Cut (X i)}

lemma Settled.full (s : Settled r h m a b) :
    Tendsto (fun i => (L i).factor * gap (a i) (b i) / r.unit m i) r.U.f (𝓝 0) := by
  obtain ⟨P,D,u,v,l⟩ := s
  change Tendsto _ _ _ at l
  apply l.congr'
  filter_upwards [u.fullGap v] with i eq
  rw [eq,h.cash_unit,div_mul_eq_div_div]

lemma Settled.adjust {a' b' : ∀ i, (L i).Cut (X i)} (s : Settled r h m a b)
    (p : ∀ᶠ i in r.U.f, a i = a' i ∧ b i = b' i) :
    Settled r h m a' b' := by
  obtain ⟨P,D,u,v,l⟩ := s
  exact ⟨P,D,(u.and p).mono fun _ x => x.2.1 ▸ x.1,
    (v.and p).mono fun _ x => x.2.2 ▸ x.1,l⟩

end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Set (Offset S.n F)} {e : Eagle s Ω}
variable {Q : Floor r h e} {R : Turret} {w : Leaf r e R} {u : e.O.Sale}

open Pillar

variable {m : R.Year I → Marker} {X : Battery (R.machine M)}
  {a b : ∀ y, (w.lamp L y).Cut (X y)}

lemma settle (v : (w.annual Q u).Valid)
    (s : ∀ᶠ t in R.U.f, Settled r h (m ∘ Prod.mk t) (X := fun i => X (t,i))
      (fun i => a (t,i)) (fun i => b (t,i))) :
    (w.annual Q u).Incl m a b := by
  refine (Slices.tendsto_year_iff ?_).mpr tendsto_const_nhds
  filter_upwards [s] with t s
  let k := w.area t
  let d := (w.annual Q u).rate
  have h := (s.full.div_const k).div_const d
  rw [zero_div,zero_div] at h
  refine h.congr (fun i => ?_)

  have eq : @drop ((w.annual Q u).shop (t,i)) _ (a (t,i)) (b (t,i)) =
      gap (a (t,i)) (b (t,i)) :=
    (gap_eq (a (t,i)) (b (t,i))).symm
  dsimp only [Function.comp_apply]
  rw [eq,Annual.cash_eq v]
  have alg (x y z k d : ℝ) : x * y / z / k / d = y / (z / (x/k) * d) := by
    rw [div_mul_eq_div_div y _ d,div_div_eq_mul_div]; ring
  exact alg _ _ _ _ _

lemma settle_ble (v : (w.annual Q u).Valid)
    (s : ∀ᶠ t in R.U.f, Settled r h (m ∘ Prod.mk t) (X := fun i => X (t,i))
      (fun i => a (t,i)) (fun i => b (t,i))) :
    Ble (wide R r) (w.lamp L) m a b :=
  Annual.ble_of_incl v (settle v s)

end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
