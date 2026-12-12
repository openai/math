module

public import OAI.NumberTheory.Vojta.Geometry.Numerical.ZeroDivisorDegree
public import OAI.NumberTheory.Vojta.Geometry.Numerical.HyperplaneSections
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.SerreVanishing
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Big

/-!
# Degree on integral curves

* Serre vanishing yields eventual equality for restriction.
* Degree (zeros of section) in terms of dimension-differences.
* Well-definedness and additivity of degree.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Numerical

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence Filter

variable {k : Type} [Field k] {X Y : Scheme.{0}}
variable {A B L : X.Line}

private theorem acyclic_of_iso (e : A.Isomorphic B) (ha : A.toMod.Acyclic) :
    B.toMod.Acyclic := by
  obtain ⟨u, hu⟩ := e
  let g := LineBundle.equivOfPrincipal u hu
  intro n hn
  have := ha n hn
  exact (g.toHom.bijective_H (fun x => (g.stalk x).bijective) n).surjective.subsingleton

variable {π : X ⟶ Sp k} [IsProjective π]

private theorem vanishing_high (ha : A.IsVeryAmple π) (L : X.Line) :
    ∀ᶠ n : ℤ in atTop, (A ^ n * L).toMod.Acyclic := by
  have := IsProjective.isProper π
  obtain ⟨ι, _, g, _, e⟩ := ha.exists_closed
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (PeriodRelations.Proper.Twists.vanishing_affine π g L.fp)
  filter_upwards [eventually_ge_atTop (m : ℤ)] with n hn
  rw [← Int.toNat_of_nonneg (show 0 ≤ n by omega), zpow_natCast]
  exact acyclic_of_iso ((e.pow _).mul (.refl L)) (hm _ (by omega))

/-- Restriction inequality is sharp in high twists. -/
public theorem Cut.eventually {j : Y ⟶ X} [IsClosedImmersion j] {s : X.Raw}
    (hc : Cut j B s) (ha : A.IsVeryAmple π) (L : X.Line) :
    ∀ᶠ n : ℤ in atTop, hd π (A ^ n * L) - hd π (A ^ n * L / B) =
      hd (j ≫ π) (j.lineMap (A ^ n * L)) := by
  filter_upwards [vanishing_high ha (L / B)] with n hn
  exact (hc.restriction π _).2.2 (by rwa [mul_div_assoc])

section

variable [IsIntegral X]

public theorem isDegree_zeros {s : X.Raw} (hs : B.Reg s) (hne : s ≠ 0) :
    IsDegree B (zeros s) :=
  ⟨1, s, 1, by rwa [mul_one], fun x => (reg_ne_zero_iff hs x).mp hne,
    fun _ => LineBundle.regAt_one .., fun _ => one_ne_zero, by rw [zeros_one]; omega⟩

variable (π)
include π

/-- There is always a presentation as a difference. -/
public theorem degree_spec (L : X.Line) : IsDegree L (degree L) := by
  obtain ⟨A, ha⟩ := IsProjective.exists_isVeryAmple π
  have := IsProjective.isProper π
  obtain ⟨n, hn⟩ := ((ample_of_very ha).eventually_isVeryAmple_mul L π).exists
  have he : Eff (L * A ^ n) := by rw [mul_comm]; exact hn.globallyGenerated.eff
  obtain ⟨s, hs, x, hx⟩ := he
  obtain ⟨t, ht, y, hy⟩ := ha.globallyGenerated.eff.pow n
  have hd : ∃ d, IsDegree L d :=
    ⟨_, A ^ n, s, t, hs,
      fun z => (reg_ne_zero_iff hs z).mp (fun e => hx.ne_zero (congrFun e x)),
      ht, fun z => (reg_ne_zero_iff ht z).mp (fun e => hy.ne_zero (congrFun e y)), rfl⟩
  rw [degree, dite_eq_left hd]
  exact hd.choose_spec

variable [IsAlgClosed k] (hdim : topologicalKrullDim X = 1)
include hdim

private theorem eventually_zeros (ha : A.IsVeryAmple π) (M : X.Line)
    {s : X.Raw} (hs : B.Reg s) (hne : ∀ x, s x ≠ 0) :
    ∀ᶠ n : ℤ in atTop, hd π (A ^ n * M * B) - hd π (A ^ n * M) = zeros s := by
  obtain ⟨_, _, _, hc⟩ := exists_cut_of_ne hs
    (fun e => hne Classical.ofNonempty (congrFun e _))
  filter_upwards [hc.eventually ha (M * B)] with n hn
  rwa [hc.hd_eq_zeros π hdim.le, ← mul_assoc, mul_div_cancel_right] at hn

private theorem eventually_isDegree (ha : A.IsVeryAmple π) (M : X.Line)
    {d : ℤ} (h : IsDegree L d) :
    ∀ᶠ n : ℤ in atTop, hd π (A ^ n * M * L) - hd π (A ^ n * M) = d := by
  obtain ⟨N, _, _, hs, hs', ht, ht', rfl⟩ := h
  filter_upwards [eventually_zeros π hdim ha M hs hs',
    eventually_zeros π hdim ha (M * L) ht ht'] with n h₁ h₂
  rw [← mul_assoc] at h₁ h₂
  omega

/-- Difference of dimensions equals degree, for large twist. -/
public theorem eventually_degree (ha : A.IsVeryAmple π) (M L : X.Line) :
    ∀ᶠ n : ℤ in atTop, hd π (A ^ n * M * L) - hd π (A ^ n * M) = degree L :=
  eventually_isDegree π hdim ha M (degree_spec π L)

/-- All presentations give the same degree. -/
public theorem isDegree_iff {d : ℤ} : IsDegree L d ↔ degree L = d := by
  refine ⟨fun h => ?_, fun e => e ▸ degree_spec π L⟩
  obtain ⟨_, ha⟩ := IsProjective.exists_isVeryAmple π
  obtain ⟨_, h₁, h₂⟩ := ((eventually_degree π hdim ha 1 L).and
    (eventually_isDegree π hdim ha 1 h)).exists
  exact h₁.symm.trans h₂

public theorem degree_eq_zeros {s : X.Raw} (hs : L.Reg s) (hne : s ≠ 0) :
    degree L = zeros s :=
  (isDegree_iff π hdim).mp (isDegree_zeros hs hne)

public theorem degree_congr (h : L.Isomorphic B) : degree L = degree B := by
  obtain ⟨_, ha⟩ := IsProjective.exists_isVeryAmple π
  obtain ⟨_, h₁, h₂⟩ := ((eventually_degree π hdim ha 1 L).and
    (eventually_degree π hdim ha 1 B)).exists
  rw [← h₁, ← h₂, hd_congr π (.mul (.refl _) h)]

public theorem degree_mul (L B : X.Line) : degree (L * B) = degree L + degree B := by
  obtain ⟨_, ha⟩ := IsProjective.exists_isVeryAmple π
  obtain ⟨_, ⟨h₁, h₂⟩, h₃⟩ := (((eventually_degree π hdim ha 1 L).and
    (eventually_degree π hdim ha L B)).and (eventually_degree π hdim ha 1 (L * B))).exists
  rw [mul_one] at h₁ h₃
  rw [← h₁, ← h₂, ← h₃, ← mul_assoc]
  omega

public theorem degree_pos (ha : A.IsVeryAmple π) : 0 < degree A := by
  have : Nontrivial X := nontrivial_of_dim (by rw [hdim]; exact zero_lt_one)
  obtain ⟨s, hs, x, hx⟩ := ha.globallyGenerated.eff
  obtain ⟨y, hy⟩ := exists_zero ha hs
  have hne : s ≠ 0 := fun e => hx.ne_zero (congrFun e x)
  rw [degree_eq_zeros π hdim hs hne]
  exact Int.natCast_pos.mpr ((finiteZeros π hdim.le hs hne).pos _ hy)

end

section

variable [IsAlgClosed k] (π)
include π

public theorem degrees_mul (L B : X.Line) :
    degrees (L * B) = degrees L + degrees B := by
  funext t
  have := t.integral
  have := t.closed
  have := IsProjective.of_isClosedImmersion t.i
  rw [Pi.add_apply, degrees, degrees, degrees, map_mul,
    degree_mul (t.i ≫ π) t.dim, Int.cast_add]

public theorem numClass_mul (L B : X.Line) :
    numClass (L * B) = numClass L + numClass B :=
  Subtype.ext (degrees_mul π L B)

public theorem numClass_congr (h : L.Isomorphic B) :
    numClass L = numClass B := by
  refine Subtype.ext (show degrees L = degrees B from funext fun t => ?_)
  have := t.integral
  have := t.closed
  have := IsProjective.of_isClosedImmersion t.i
  rw [degrees, degrees, degree_congr (t.i ≫ π) t.dim (h.pull t.i)]

private def numHom (π : X ⟶ Sp k) [IsProjective π] :
    Additive X.Line →+ NOne X :=
  AddMonoidHom.mk' (fun L => numClass L.toMul) (fun _ _ => numClass_mul π _ _)

public theorem numClass_one : numClass (1 : X.Line) = 0 :=
  (numHom π).map_zero

public theorem numClass_pow (L : X.Line) (n : ℕ) : numClass (L ^ n) = n • numClass L :=
  map_nsmul (numHom π) n (Additive.ofMul L)

public theorem numClass_zpow (L : X.Line) (n : ℤ) : numClass (L ^ n) = n • numClass L :=
  map_zsmul (numHom π) n (Additive.ofMul L)

public theorem numClass_div (L B : X.Line) : numClass (L / B) = numClass L - numClass B :=
  map_sub (numHom π) (Additive.ofMul L) (Additive.ofMul B)

end

/-- Restrict numerical proportionality along closed immersion. -/
public theorem numClass_restrict (j : Y ⟶ X) [IsClosedImmersion j]
    {n : ℤ} (h : numClass L = n • numClass A) :
    numClass (j.lineMap L) = n • numClass (j.lineMap A) := by
  refine Subtype.ext (funext fun t => ?_)
  have := t.closed
  let t' : Test X := ⟨_, t.integral, t.dim, t.i ≫ j, inferInstance⟩
  have h' := congrArg (fun z : NOne X => z.val t') h
  change (degree ((t.i ≫ j).lineMap L) : ℝ) =
    n • (degree ((t.i ≫ j).lineMap A) : ℝ) at h'
  rw [Scheme.Hom.comp_lineMap] at h'
  exact h'

public theorem degree_eq_mul [IsIntegral X] (hdim : topologicalKrullDim X = 1)
    {n : ℤ} (h : numClass L = n • numClass A) :
    degree L = n * degree A := by
  let t : Test X := ⟨X, inferInstance, hdim, 𝟙 X, inferInstance⟩
  have h' := congrArg (fun z : NOne X => z.val t) h
  change (degree (Scheme.Hom.lineMap (𝟙 X) L) : ℝ) =
    n • (degree (Scheme.Hom.lineMap (𝟙 X) A) : ℝ) at h'
  rw [Scheme.Hom.id_lineMap, MonoidHom.id_apply, MonoidHom.id_apply,
    zsmul_eq_mul, ← Int.cast_mul] at h'
  exact Int.cast_injective h'

end OAI.NumberTheory.Vojta.Geometry.Numerical
