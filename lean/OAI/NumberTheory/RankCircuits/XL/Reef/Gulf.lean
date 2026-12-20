module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Pier
public import OAI.NumberTheory.RankCircuits.XL.Reef.Probe
public import OAI.NumberTheory.RankCircuits.XL.Reef.Reduction
public import OAI.NumberTheory.RankCircuits.XL.North.Current
public import OAI.Algebra.Order.MultiplicationBounds

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal Matrix WeierstrassCurve

variable {p q : Nat.Primes} {E : WeierstrassCurve ℚ} {W : WeierstrassCurve ℤ_[q]} {V : GRep p}

abbrev gulf (W : WeierstrassCurve ℤ_[q]) := W.map (algebraMap _ (QL q))
abbrev isle (W : WeierstrassCurve ℤ_[q]) := island (shoal W) (kL q)

lemma sub_bound {x y : QL q} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x-y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx (by rwa [norm_neg]))

/-- Lagoon for QL. -/
def spray (q : Nat.Primes) : Lagoon (QL q) (kL q) where
  Res x a := ‖x‖ ≤ 1 ∧ small q x = a
  unique' h h' := h.2.symm.trans h'.2
  one := by simp
  sub' := by
    rintro x y a b ⟨hx,rfl⟩ ⟨hy,rfl⟩
    exact ⟨sub_bound hx hy, small_sub q hx hy⟩
  mul' := by
    rintro x y a b ⟨hx,rfl⟩ ⟨hy,rfl⟩
    exact ⟨by rw [norm_mul]; exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy, small_mul q hx hy⟩
  huge_inv {x} h := by
    have hx : 1 < ‖x‖ := lt_of_not_ge (fun h' => h ⟨_,h',rfl⟩)
    have hi : ‖x⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hx
    exact ⟨hi.le,(small_zero_iff q hi.le).mpr hi⟩

lemma spray_zero {x} : (spray q).Res x 0 ↔ ‖x‖ < 1 :=
  ⟨fun h => (small_zero_iff q h.1).mp h.2,
   fun h => ⟨h.le,(small_zero_iff q h.le).mpr h⟩⟩

lemma spray_bdd {x} : (spray q).Bdd x ↔ ‖x‖ ≤ 1 :=
  ⟨fun ⟨_,h⟩ => h.1,fun h => ⟨_,h,rfl⟩⟩

lemma sea (W : WeierstrassCurve ℤ_[q]) : (spray q).Coast (gulf W) (isle W) := by
  rw [isle,island,shoal,WeierstrassCurve.map_map]
  apply Lagoon.Coast.of_map
  intro x
  refine ⟨bound_intQL q x, ?_⟩
  rw [RingHom.comp_apply,small_int,
    show surf q (kL q) = algebraMap _ _ from Subsingleton.elim ..]

lemma pond_gulf (W : WeierstrassCurve ℤ_[q]) :
    (pond W).map (algebraMap _ (QL q)) = gulf W := by
  rw [pond,gulf,WeierstrassCurve.map_map,
    ← IsScalarTower.algebraMap_eq ℤ_[q] ℚ_[q] (QL q)]

lemma Hosts.gulf_elliptic [E.IsElliptic] (h : Hosts E W) : (gulf W).IsElliptic := by
  have := h.elliptic
  rw [← pond_gulf]; infer_instance

private lemma gulf_comm (g : GLoc q) :
    RingHom.comp (g : QL q →+* QL q) (algebraMap ℚ_[q] (QL q)) = algebraMap _ _ :=
  DFunLike.ext _ _ g.commutes

lemma gulf_action_ok (g : GLoc q) : (gulf W).map (g : QL q →+* QL q) = gulf W := by
  rw [← pond_gulf,WeierstrassCurve.map_map,gulf_comm]

/-- Local Galois action. -/
def ride (g : GLoc q) : Pt (gulf W) →+ Pt (gulf W) := Pt.map _ (gulf_action_ok g)

variable {P Q : Pt (gulf W)} {P' : Pt (isle W)}

@[simp] lemma ride_zero_iff (g : GLoc q) : ride g P = 0 ↔ P = 0 := Pt.map_eq_zero ..

@[simp] lemma ride_x (g : GLoc q) : (ride g P).x = g P.x := Pt.x_map ..
@[simp] lemma ride_y (g : GLoc q) : (ride g P).y = g P.y := Pt.y_map ..
@[simp] lemma ride_dy (g : GLoc q) : (ride g P).dy = g P.dy := Pt.dy_map ..

lemma ride_mul (g h : GLoc q) (P : Pt (gulf W)) :
    ride (g*h) P = ride g (ride h P) := by
  apply Pt.ext <;> simp

lemma spec_frob (h : (spray q).Spec P P') :
    (spray q).Spec (ride (frob q) P) (Island.fr _ _ P') := by
  apply h.map
  rintro x _ ⟨hx,rfl⟩
  exact ⟨(norm_gloc _ x).le.trans hx,small_frob q x⟩

lemma spec_inertia {g : GLoc q} (hg : g ∈ inertia q) (h : (spray q).Spec P P') :
    (spray q).Spec (ride g P) P' := by
  let i := RingHom.id (kL q)
  have hi : (isle W).map i = isle W := by ext <;> rfl
  have he : Pt.map i hi P' = P' := by apply Pt.ext <;> simp [i]
  rw [← he]
  apply h.map
  rintro x _ ⟨hx,rfl⟩
  exact ⟨(norm_gloc _ x).le.trans hx,small_inertia q hg x⟩

abbrev coast (W : WeierstrassCurve ℤ_[q]) := (sea W).shore

lemma coast_frob (h : P ∈ coast W) : ride (frob q) P ∈ coast W := by
  obtain ⟨_,h⟩ := h
  exact ⟨_,spec_frob h⟩

abbrev fro (q : Nat.Primes) (V : GRep p) := V.rho (loc q (frob q))

/-- Local realization, p odd and distinct from q. -/
structure Buoy (W : WeierstrassCurve ℤ_[q]) (V : GRep p)
    extends Mesh p (Pt (gulf W)) where
  large : 2 < p.val
  ne : q ≠ p
  action (g : GLoc q) (k v) : ride g (node k v) = node k (V.rho (loc q g) *ᵥ v)

private abbrev actG (g : GLoc q) := Pt.act (A := E) (g : QL q →+* QL q)

private lemma link [E.IsElliptic] (h : Hosts E W) :
    ∃ f : Pt (spread E QB) →+ Pt (gulf W), Function.Injective f ∧
      ∀ (g : GLoc q) (P), ride g (f P) = f (Pt.act (loc q g : QB →+* QB) P) := by
  obtain ⟨c,hc⟩ := h
  let d := c.map (algebraMap _ (QL q))
  have hd : d • spread E (QL q) = gulf W := by
    rw [← pond_gulf, ← hc, ← map_variableChange, spread_map]
  let e := Pt.change d hd
  have pass (g : GLoc q) (P) : ride g (e P) = e (actG g P) := by
    apply Pt.map_change
    unfold d
    rw [VariableChange.map_map,gulf_comm]
  refine ⟨e.toAddMonoidHom.comp (Pt.act (via q)), e.injective.comp (Pt.act_injective _),
    fun g P => ?_⟩
  change ride g (e (Pt.act (via q) P)) = e (Pt.act (via q) (Pt.act (loc q g) P))
  rw [pass]
  apply congrArg e
  unfold actG
  rw [Pt.act_act,Pt.act_act]
  congr 2
  exact DFunLike.ext _ _ (fun x => (via_loc q g x).symm)

lemma Realizes.buoy [Geometry] [E.IsElliptic] (r : Realizes E V) (h : Hosts E W)
    (hp : 2 < p.val) (hn : q ≠ p) : Nonempty (Buoy W V) := by
  obtain ⟨f,hf,ha⟩ := link h
  obtain ⟨r⟩ := r
  have := h.gulf_elliptic
  refine ⟨⟨r.push (Geometry.fibrous _) (Geometry.fibrous _) f hf,hp,hn,fun g k v => ?_⟩⟩
  exact (ha g _).trans (congrArg f (r.action _ k v))

namespace Buoy
variable (b : Buoy W V)
include b

lemma probe : Probe q (fro q V) := ⟨b.ne,(V.det _).trans (cycl_frob b.ne.symm)⟩

lemma ink (k : ℕ) : (((p.val ^ k : ℕ)) : kL q) ≠ 0 := by
  rw [Nat.cast_pow]
  exact pow_ne_zero k ((CharP.cast_eq_zero_iff _ q.val _).not.mpr
    (fun h => b.ne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp h))))

lemma odd_pow (k : ℕ) : Odd (p.val ^ k) :=
  (p.prop.odd_of_ne_two b.large.ne').pow

end Buoy
end OAI.NumberTheory.RankCircuits.XL.Reef
