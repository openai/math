module
public import OAI.NumberTheory.RankCircuits.EC.Curve
public import OAI.NumberTheory.RankCircuits.EC.Coord

/-!
# Archimedean uniformization and model
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

structure Fits (T : Theta) (a b : ℤ) : Prop where
  A : T.A = a
  B : T.B = b

namespace Fits

variable {T : Theta} {a b : ℤ} (h : Fits T a b)

include h

lemma g2 : T.pair.g₂ = -4 * (a:ℂ) := by rw [←h.A,Theta.A]; ring
lemma g3 : T.pair.g₃ = -4 * (b:ℂ) := by rw [←h.B,Theta.B]; ring

lemma smooth : Smooth a b ℂ := by
  rw [Smooth,discriminant_cast,show -16*(4*(a:ℂ)^3 + 27*(b:ℂ)^2) =
    disc T.pair.g₂ T.pair.g₃ by rw [h.g2,h.g3,disc]; ring]
  exact disc_ne _

lemma on {P} (hp : P ≠ 0) : On a b (T.x P) (T.y P) := by
  rw [On,T.y_sq hp,h.A,h.B]

lemma chord {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) (hne : P+Q ≠ 0) :
    Chord a (T.x P) (T.y P) (T.x Q) (T.y Q)
      (T.x (P+Q)) (T.y (P+Q)) (T.slope P Q) := by
  have c := T.chord hp hq hne
  refine ⟨?_,c.x_add,c.y_add⟩
  by_cases eq : T.x P = T.x Q

  · rcases (T.x_eq_iff hp hq).mp eq with rfl|rfl
    · exact Slope.self (by rw [←h.A,c.tangent eq])
    · exact (hne (neg_add_cancel Q)).elim
  · exact Slope.of_ne (h.on hp) (h.on hq) eq c.slope_eq.symm

def curve : Curve a b ℂ Pt where
  smooth := h.smooth
  x := T.x
  y := T.y
  x0 := T.x_zero
  y0 := T.y_zero
  on := h.on
  exists_pt hxy := T.xy_surj (by rw [h.A,h.B]; exact hxy)
  inj := T.xy_inj
  x_neg := T.x_neg
  y_neg := T.y_neg
  add hp hq ne := ⟨_,h.chord hp hq ne⟩

lemma bijective (g : ℂ ≃+* ℂ) : Function.Bijective (h.curve.map h.curve g.toRingHom) :=
  ⟨h.curve.map_injective .., fun P ↦
    (h.curve.mem_range _ _ P).mpr ⟨g.surjective _,g.surjective _⟩⟩

def model : Model where
  T := T
  a := a
  b := b
  g2 := (div_eq_iff (pow_ne_zero _ T.sne)).mp (T.scale.g₂.symm.trans h.g2)
  g3 := (div_eq_iff (pow_ne_zero _ T.sne)).mp (T.scale.g₃.symm.trans h.g3)
  disc := by exact_mod_cast h.smooth.disc
  auto g := AddEquiv.ofBijective _ (h.bijective g)
  auto_x g := h.curve.x_map h.curve g.toRingHom
  auto_y g := h.curve.y_map h.curve g.toRingHom

end Fits

instance : Inhabited (Bichar Pt ℂ) := ⟨{
  toFun _ _ := 1
  nz _ _ := one_ne_zero
  left _ _ _ := (one_mul _).symm
  right _ _ _ := (one_mul _).symm
}⟩

lemma exists_fits {a b} (h : 4*a^3 + 27*b^2 ≠ 0) : ∃ T, Fits T a b := by
  have d : disc (-4 * (a:ℂ)) (-4 * (b:ℂ)) ≠ 0 := by
    rw [show disc (-4 * (a:ℂ)) (-4 * (b:ℂ)) = (discriminant a b : ℂ) by
      rw [disc,discriminant_cast]; ring]
    exact smooth_char_zero h
  obtain ⟨τ,e⟩ := surj_j (invariant (-4 * (a:ℂ)) (-4 * (b:ℂ)))
  rw [j_pairJ] at e
  obtain ⟨s,sne,h2,h3⟩ := scale_of_invariant (disc_ne (stdPair τ)) d e
  let T : Theta := ⟨τ,s,sne,default⟩
  have e2 : T.pair.g₂ = -4 * (a:ℂ) := T.scale.g₂.trans h2.symm
  have e3 : T.pair.g₃ = -4 * (b:ℂ) := T.scale.g₃.trans h3.symm
  exact ⟨T,by rw [Theta.A,e2]; ring, by rw [Theta.B,e3]; ring⟩

namespace Model

variable (E : Model)

lemma fits : Fits E.T E.a E.b where
  A := by
    rw [Theta.A,E.T.scale.g₂,E.g2,mul_div_cancel_right₀ _ (pow_ne_zero _ E.T.sne)]
    ring
  B := by
    rw [Theta.B,E.T.scale.g₃,E.g3,mul_div_cancel_right₀ _ (pow_ne_zero _ E.T.sne)]
    ring

def curve : Curve E.a E.b ℂ Pt := E.fits.curve

@[simp] lemma curve_x : E.curve.x = E.T.x := rfl
@[simp] lemma curve_y : E.curve.y = E.T.y := rfl

lemma smooth : Smooth E.a E.b ℂ := E.curve.smooth

lemma on {P} (hp : P ≠ 0) : On E.a E.b (E.T.x P) (E.T.y P) := E.fits.on hp

lemma chord {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) (hne : P+Q ≠ 0) :
    Chord E.a (E.T.x P) (E.T.y P) (E.T.x Q) (E.T.y Q)
      (E.T.x (P+Q)) (E.T.y (P+Q)) (E.T.slope P Q) :=
  E.fits.chord hp hq hne

attribute [simp] auto_x auto_y

lemma auto_eq_map (g) (P) : E.auto g P = E.curve.map E.curve g.toRingHom P :=
  E.curve.ext (by simp) (by rw [Curve.x_map]; exact E.auto_x ..)
    (by rw [Curve.y_map]; exact E.auto_y ..)

@[simp] lemma auto_one (P) : E.auto 1 P = P :=
  E.curve.ext (by simp) (E.auto_x ..) (E.auto_y ..)

lemma auto_mul (g h) (P) : E.auto (g*h) P = E.auto g (E.auto h P) := by
  apply E.curve.ext <;> simp

lemma auto_inv (g) : E.auto g⁻¹ = (E.auto g).symm := by
  ext P : 1
  apply (E.auto g).injective
  rw [←auto_mul,mul_inv_cancel,auto_one, AddEquiv.apply_symm_apply]

lemma auto_congr {g h : ℂ ≃+* ℂ} {P}
    (hx : g (E.T.x P) = h (E.T.x P)) (hy : g (E.T.y P) = h (E.T.y P)) :
    E.auto g P = E.auto h P := by
  apply E.curve.ext <;> simp [hx,hy]

@[simp] lemma auto_slope (g) (P Q) :
    E.T.slope (E.auto g P) (E.auto g Q) = g (E.T.slope P Q) := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp
  rcases eq_or_ne Q 0 with rfl|hq
  · simp
  rcases eq_or_ne (P+Q) 0 with eq|ne
  · rw [E.T.slope_of_sum eq, E.T.slope_of_sum (by rw [←map_add,eq,map_zero]),map_zero]
  have c := (E.chord hp hq ne).map g.toRingHom
  apply (E.chord (by simpa) (by simpa) (by simpa [←map_add])).unique _
    E.smooth (E.on (by simpa))
  simp only [auto_x,auto_y]
  exact c.toSlope

lemma auto_zeta (g) {P} (hp : IsOfFinAddOrder P) :
    E.T.zeta (E.auto g P) = g (E.T.zeta P) := by
  let f : Pt →+ ℂ := {
    toFun Q := E.T.zeta (E.auto g Q) - g (E.T.zeta Q)
    map_zero' := by simp
    map_add' Q R := by
      have e := E.auto_slope g Q R
      simp only [Theta.slope,map_sub] at e
      rw [map_add]
      linear_combination e
  }
  have e : addOrderOf P • f P = 0 := by rw [←map_nsmul,addOrderOf_nsmul_eq_zero,map_zero]
  exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_left hp.addOrderOf_pos.ne')

end Model
end OAI.NumberTheory.RankCircuits.EC
