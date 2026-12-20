module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Geometry
public import OAI.NumberTheory.RankCircuits.EC.Model
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve

/-- Match to a short-form curve. -/
structure Berth (T : EC.Theta) (E : WeierstrassCurve ℂ) : Prop where
  a₁ : E.a₁ = 0
  a₂ : E.a₂ = 0
  a₃ : E.a₃ = 0
  a₄ : E.a₄ = T.A
  a₆ : E.a₆ = T.B

namespace Berth

variable {T : EC.Theta} {E : WeierstrassCurve ℂ} [E.IsElliptic]
variable (b : Berth T E)

open scoped Classical in
def seat (b : Berth T E) (P : EC.Pt) : Pt E :=
  if hp : P = 0 then 0 else
    Pt.mk E (T.x P) (T.y P) (by rw [T.y_sq hp, b.a₁, b.a₂, b.a₃, b.a₄, b.a₆]; ring)

@[simp] lemma seat_zero : b.seat 0 = 0 := by simp [seat]
@[simp] lemma seat_eq_zero (P) : b.seat P = 0 ↔ P = 0 := by
  by_cases h : P = 0 <;> simp [seat,h]

variable {P Q : EC.Pt}

lemma seat_ne (hp : P ≠ 0) : b.seat P ≠ 0 := (b.seat_eq_zero _).not.mpr hp

@[simp] lemma seat_x (P) : (b.seat P).x = T.x P := by
  by_cases h : P = 0 <;> simp [seat,h]
@[simp] lemma seat_y (P) : (b.seat P).y = T.y P := by
  by_cases h : P = 0 <;> simp [seat,h]

private lemma seat_chord (hp : P ≠ 0) (hq : Q ≠ 0) (ha : P + Q ≠ 0) :
    Pt.Chord (b.seat P) (b.seat Q) (T.slope P Q) := by
  have h := T.chord hp hq ha
  by_cases hx : T.x P = T.x Q
  · obtain rfl := ((T.x_eq_iff hp hq).mp hx).resolve_right
      (add_eq_zero_iff_eq_neg.not.mp ha)
    apply Pt.Chord.tangent (b.seat_ne hp)
    simpa [Pt.dx,Pt.dy,b.a₁,b.a₂,b.a₃,b.a₄] using (h.tangent hx).symm
  · apply Pt.Chord.secant (b.seat_ne hp) (b.seat_ne hq) (by simpa)
    simpa using h.slope_eq.symm

lemma seat_add (P Q) : b.seat (P+Q) = b.seat P + b.seat Q := by
  by_cases hp : P = 0
  · simp [hp]
  by_cases hq : Q = 0
  · simp [hq]
  by_cases ha : P + Q = 0
  · rw [ha, b.seat_zero]
    symm
    rw [Pt.add_eq_zero_iff (b.seat_ne hp) (b.seat_ne hq), add_eq_zero_iff_eq_neg.mp ha]
    simp [b.a₁,b.a₃]
  have h := T.chord hp hq ha
  have c := b.seat_chord hp hq ha
  have hx : (b.seat (P+Q)).x = (b.seat P + b.seat Q).x := by
    simpa [c.x_add,b.a₁,b.a₂] using h.x_add
  refine Pt.eq_of_xy (b.seat_ne ha) c.ne hx ?_
  rw [c.y_add, ← hx, b.a₁, b.a₃, b.seat_x,b.seat_x,b.seat_y,b.seat_y,h.y_add]
  ring

lemma surj : Function.Surjective b.seat := by
  intro P
  by_cases hp : P = 0
  · exact ⟨0, by rw [b.seat_zero,hp]⟩
  have h : P.y^2 = P.x^3 + T.A*P.x + T.B := by
    simpa [b.a₁,b.a₂,b.a₃,b.a₄,b.a₆] using Pt.eqn hp
  obtain ⟨U,hu,hx,hy⟩ := T.xy_surj h
  exact ⟨U,Pt.eq_of_xy (b.seat_ne hu) hp ((b.seat_x _).trans hx) ((b.seat_y _).trans hy)⟩

def equiv (b : Berth T E) : EC.Pt ≃+ Pt E :=
  let f : EC.Pt →+ Pt E := ⟨⟨b.seat,b.seat_zero⟩,b.seat_add⟩
  AddEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).mpr (fun P => (b.seat_eq_zero P).mp),
    b.surj⟩

lemma x_equiv (P) : (b.equiv P).x = T.x P := b.seat_x P
lemma y_equiv (P) : (b.equiv P).y = T.y P := b.seat_y P

end Berth

-- Adapting OAI.NumberTheory.RankCircuits.EC.Model exists_fits.
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic in
private lemma berth_exists (E : WeierstrassCurve ℂ) [E.IsElliptic] [E.IsShortNF] :
    ∃ T, Berth T E := by
  have d : disc (-4*E.a₄) (-4*E.a₆) ≠ 0 := by
    have : disc (-4*E.a₄) (-4*E.a₆) = E.Δ := by rw [disc,E.Δ_of_isShortNF]; ring
    rw [this]
    exact E.isUnit_Δ.ne_zero
  obtain ⟨τ,e⟩ := surj_j (invariant (-4*E.a₄) (-4*E.a₆))
  rw [j_pairJ] at e
  obtain ⟨s,sne,h2,h3⟩ := scale_of_invariant (disc_ne (stdPair τ)) d e
  let T : EC.Theta := ⟨τ,s,sne,default⟩
  have e2 : T.pair.g₂ = -4*E.a₄ := T.scale.g₂.trans h2.symm
  have e3 : T.pair.g₃ = -4*E.a₆ := T.scale.g₃.trans h3.symm
  exact ⟨T,E.a₁_of_isShortNF,E.a₂_of_isShortNF,E.a₃_of_isShortNF,
    by rw [EC.Theta.A,e2]; ring,
    by rw [EC.Theta.B,e3]; ring⟩

lemma complex_uniform (E : WeierstrassCurve ℂ) [E.IsElliptic] :
    Nonempty (EC.Pt ≃+ Pt E) := by
  obtain ⟨c,hc⟩ := E.exists_variableChange_isShortNF
  obtain ⟨_,b⟩ := berth_exists (c • E)
  exact ⟨b.equiv.trans (Pt.change c rfl).symm⟩

lemma complex_fibrous (E : WeierstrassCurve ℂ) [E.IsElliptic] : Fibrous (Pt E) := by
  obtain ⟨e⟩ := complex_uniform E
  intro n hn Q
  have : NeZero n := ⟨hn⟩
  let S := e.symm Q
  let Z := EC.pr (EC.Z.frac n S.up)
  have hz : n • Z = e.symm Q := by
    unfold Z S
    rw [← map_nsmul, EC.Z.nsmul_frac, EC.pr_up]
  let f : EC.Grid n ≃ Pull n Q :=
    { toFun := fun T => ⟨e (Z + T), by
        rw [← map_nsmul, smul_add, hz, T.val_killed, add_zero, e.apply_symm_apply]⟩
      invFun := fun P => ⟨e.symm P - Z, EC.mem_grid.mpr (by
        rw [smul_sub, hz, ← map_nsmul, P.prop, sub_self])⟩
      left_inv := fun T => Subtype.ext (show e.symm (e (Z+T)) - Z = T by simp)
      right_inv := fun P => Subtype.ext (show e (Z + (e.symm P - Z)) = P by simp) }
  rw [← Nat.card_congr f, Nat.card_eq_fintype_card, EC.Grid.card]

end OAI.NumberTheory.RankCircuits.XL.Reef
