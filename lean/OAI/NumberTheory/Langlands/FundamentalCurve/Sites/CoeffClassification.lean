module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Torsor.TorsorCalc

/-!
# Full faithfulness and uniqueness for universal transports
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}

variable {G H K : Type}
  [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  [Group K] [TopologicalSpace K]

namespace TransLaw

/-- Equivariant map of framed torsors over a homomorphism, also carrying the homomorphism.
Coordinates are read in the target frame. -/
@[ext]
structure Map (S : TransLaw D G) (T : TransLaw D H) where
  phi : G →ₜ* H
  val (X : D.Test) : C(X.base.space, H)
  natural {X Y : D.Test} (f : X ⟶ Y) (x) :
    val X x * phi (S.trans f x) = T.trans f x * val Y (locMap f x)

variable {S : TransLaw D G} {T : TransLaw D H} {U : TransLaw D K}

/-- Underlying frame morphism. -/
def Map.hom (a : Map S T) : (S.push a.phi).Hom T where
  val := a.val
  natural := a.natural

/-- Identity. -/
def idMap (S : TransLaw D G) : Map S S where
  phi := .id _
  val _ := .const _ 1
  natural _ _ := by simp


/-- Composite. -/
def Map.comp [ContinuousMul K] (b : Map T U) (a : Map S T) : Map S U where
  phi := b.phi.comp a.phi
  val X :=
    ⟨fun x => b.val X x * b.phi (a.val X x),
     (b.val X).continuous.mul (b.phi.continuous.comp (a.val X).continuous)⟩
  natural {X Y} f x := by
    change (_ * b.phi (a.val X x)) * b.phi (a.phi (S.trans f x)) =
      _ * (b.val Y (locMap f x) * _)
    rw [mul_assoc, ← map_mul, a.natural, map_mul, ← mul_assoc, b.natural, mul_assoc]

variable [IsTopologicalGroup H]

/-- Right translation changes the map and conjugates the homomorphism. -/
def Map.translate (a : Map S T) (c : H) : Map S T where
  phi := {
    toFun := fun g => c⁻¹ * a.phi g * c
    map_one' := by simp
    map_mul' := by intros; simp [mul_assoc]
    continuous_toFun := (continuous_const.mul a.phi.continuous).mul continuous_const }
  val X := a.val X * (.const _ c)
  natural {X Y} f x := by
    change (a.val X x * c) * (c⁻¹ * a.phi _ * c) = _ * (_ * c)
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel_right, a.natural, mul_assoc]

/-- Comparison of two maps. -/
def Map.compare (a b : Map S T) : (S.push a.phi).Hom (S.push b.phi) where
  val X := (b.val X)⁻¹ * a.val X

  natural {X Y} f x := by
    simp only [push_trans, ContinuousMap.mul_apply, ContinuousMap.inv_apply]
    apply mul_left_cancel (a := b.val X x)
    rw [← mul_assoc, mul_inv_cancel_left, a.natural, ← mul_assoc (b.val X x),
      b.natural, mul_assoc, mul_inv_cancel_left]

/-- Arrow of pushed torsors given by a conjugator. -/
def homConst (S : TransLaw D G) {φ ψ : G →ₜ* H} (c : H)
    (h : ∀ g, c * φ g = ψ g * c) : (S.push φ).Hom (S.push ψ) where
  val _ := .const _ c
  natural _ _ := h _

end TransLaw

private theorem hasTest_of_const
    (h : ∃! m : Bool, ∀ X : D.Test, ∀ _ : X.base.space, false = m) :
    ∃ X : D.Test, Nonempty X.base.space := by
  by_contra! hn
  exact Bool.false_ne_true (h.unique (fun _ _ => rfl)
    (fun X x => ((hn X).false x).elim))

theorem SimpleSite.hasTest (h : SimpleSite D) : ∃ X : D.Test, Nonempty X.base.space :=
  hasTest_of_const (h.constant (fun _ => .const _ false) (fun _ _ => rfl))

namespace Universal

open TransLaw
variable {S : TransLaw D G} {T : TransLaw D H}

/-- Constant coefficients are recovered as global bracket sections. -/
theorem constant (h : Universal S) {M : Type} [TopologicalSpace M] [MetrizableSpace M]
    (s : (X : D.Test) → C(X.base.space, M))
    (hs : ∀ {X Y : D.Test} (f : X ⟶ Y) x, s Y (locMap f x) = s X x) :
    ∃! m, ∀ X x, s X x = m := by

  obtain ⟨m, ⟨_, hm⟩, hu⟩ := h.fixed (.trivial G M) ⟨s, hs⟩
  exact ⟨m, hm, fun _ h => hu _ ⟨fun _ => rfl, h⟩⟩

theorem hasTest (h : Universal S) : ∃ X : D.Test, Nonempty X.base.space :=
  hasTest_of_const (h.constant (fun _ => .const _ false) (fun _ _ => rfl))

variable [IsTopologicalGroup H] [MetrizableSpace H]

/-- Arrow calculation (FC:rec:groupoid, standard:torsor). Together with
`homConst`, gives precisely all arrows as ordinary conjugators. -/
theorem conjugator (h : Universal S) {φ ψ : G →ₜ* H} (a : (S.push φ).Hom (S.push ψ)) :
    ∃! c : H, (∀ g, c * φ g = ψ g * c) ∧ (∀ X x, a.val X x = c) := by
  let A : ActOn G H := {
    ap g c := ψ g * c * (φ g)⁻¹
    ap_one _ := by simp
    ap_mul _ _ _ := by simp [mul_assoc]
    continuous := ((ψ.continuous.comp continuous_fst).mul continuous_snd).mul
      (φ.continuous.comp continuous_fst).inv }
  let s : S.Section A := ⟨a.val, by
    intro X Y f x
    change ψ (S.trans f x) * _ * (φ (S.trans f x))⁻¹ = _
    have e := a.natural f x
    simp only [push_trans] at e
    rw [← e, mul_inv_cancel_right]⟩
  obtain ⟨c, ⟨hc,hv⟩, -⟩ := h.fixed A s
  obtain ⟨X, ⟨x⟩⟩ := h.hasTest

  refine ⟨c, ⟨fun g => ?_, hv⟩, fun _ h => (h.2 X x).symm.trans (hv X x)⟩
  exact (mul_inv_eq_iff_eq_mul.mp (hc g)).symm

/-- Evaluation at any spectrum point separates maps to an arbitrary transport. -/
theorem map_ext (h : Universal S) (a b : Map S T) (x : X.base.space)
    (e : a.val X x = b.val X x) : a = b := by
  obtain ⟨c, ⟨hc,hv⟩, -⟩ := h.conjugator (a.compare b)
  have v Y y : (b.val Y y)⁻¹ * a.val Y y = c := hv Y y
  have hc1 : c = 1 := by rw [← v X x, e, inv_mul_cancel]
  subst c
  refine Map.ext ?_ ?_
  · ext g; simpa using hc g
  · ext Y y; exact ((inv_mul_eq_one).mp (v Y y)).symm

/-- All maps are unique translates. -/
theorem translate (h : Universal S) (a b : Map S T) :
    ∃! c : H, a.translate c = b := by
  obtain ⟨X, ⟨x⟩⟩ := h.hasTest
  refine ⟨(a.val X x)⁻¹ * b.val X x, h.map_ext _ _ x (mul_inv_cancel_left ..), ?_⟩
  rintro c rfl
  exact (inv_mul_cancel_left _ _).symm

end Universal

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
