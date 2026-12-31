module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Mount
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Map.Yaw
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Ramp from a unary counter

The face is one of the two parts of the peak face; fee coordinates
are imported along the given geometric map, aperture remains zero.
A live unary label need not itself be live in the peak geometry, but
adding it preserves live peak labels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open Lab Wall Supply PIT


namespace Mount

variable {R : Roster} {S : Shape R} {F G : Face}

/-- Width map importing a unary face with zero aperture increment. -/
def inlet (m : Mount S F) (G : Face) {A : Type} [Field A] :
    (G → A) →ₗ[A] (Wing F → A) :=
  m.nominal.toLinearMap.comp ((G.extendTo F).prod 0)

structure IsRamp (m : Mount S F) {P : Counter S G} (i : P.Map m.Q) : Prop where
  source : P.Healthy
  mount : m.Good
  good : i.Good
  sub : G ⊆ F
  width : i.base = m.inlet G

variable (m : Mount S F) {P : Counter S G} (i : P.Map m.Q)
  {T : Type} (U : UFrame T)

def convert : P.Yaw →+ m.Yaw U := AddMonoidHom.prod 0 i.yaw.toAddMonoidHom

namespace IsRamp

variable {m i} (r : m.IsRamp i)
include r

lemma forward {x : Col → ℚ} (hx : G.supports x) (a : P.Yaw) :
    i.mat (P.ledger.label x a) = (m.head U).label x (m.convert i U a) := by
  rw [m.label_def]
  change i.mat (P.costs.pair (G.pack x,a)) =
    m.Q.costs.pair (m.nominal (F.pack x,Sway.limitHom _ 0),i.yaw a)
  rw [r.good.mat_pair r.mount.healthy, r.width, ← hx.extendTo_pack F, map_zero]
  rfl

lemma convert_bill (d : P.E) :
    m.convert i U (P.bill d) = m.bill U (r.good.depth r.mount.healthy d) :=
  Prod.ext rfl (r.good.yaw_val r.mount.healthy _)

lemma eff {a} (ha : P.ledger.eff a) : (m.head U).eff (m.convert i U a) :=
  ⟨Filter.Eventually.of_forall fun _ => le_rfl,r.good.yaw_mem r.mount.healthy ha⟩

lemma live_add {x y a b} (u : (m.head U).live x b) (p : P.ledger.live y a) :
    (m.head U).live (x+y) (b+m.convert i U a) := by
  rw [live_def,m.label_add, ← r.forward U p.1, map_add, ← r.good.qr_mat r.mount.healthy]
  refine ⟨fun c hc => ?_, u.2.add_silver (r.good.silver r.mount.healthy p.2.1)⟩
  rw [Pi.add_apply,u.1 c hc,p.1 c (fun q => hc (r.sub q)),add_zero]

end IsRamp

lemma inlet_inl {A : Type} [Field A] (x : G → A) (c : F) :
    m.inlet G x (.inl c) = G.extend x c := by
  change _ - (0:A) * _ = _
  rw [zero_mul, sub_zero]
  rfl

lemma inlet_inr {A : Type} [Field A] (x : G → A) (c : Unit) :
    m.inlet G x (.inr c) = 0 := rfl

lemma inlet_nonneg {x : G → ℝ} (hx : 0 ≤ x) : 0 ≤ m.inlet G x := by
  rintro (i|i)
  · rw [m.inlet_inl]
    exact Face.extend_nonneg hx _
  · exact le_rfl

lemma inlet_qr (x : G → ℚ) : m.inlet G (qr x) = qr (m.inlet G x) := by
  funext i
  rcases i with i|i
  · change _ = ((m.inlet G x (.inl i) : ℚ):ℝ)
    rw [m.inlet_inl,m.inlet_inl,G.extend_apply,G.extend_apply]
    split
    · rfl
    · exact Rat.cast_zero.symm
  · exact Rat.cast_zero.symm

lemma rx_inlet : rx (m.inlet G) = m.inlet G := by
  refine LinearMap.ext (congrFun (dense_qr.equalizer (rx (m.inlet G)).continuous_of_finiteDimensional
    (m.inlet G (A:=ℝ)).continuous_of_finiteDimensional ?_))
  exact funext fun x => (rx_qr ..).trans (m.inlet_qr x).symm

variable {m i}
lemma IsRamp.wd (r : m.IsRamp (P := P) i) : i.wd = m.inlet G := by
  rw [Counter.Map.wd,r.width,m.rx_inlet]

end Mount
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
