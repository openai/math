module

public import OAI.NumberTheory.Transcendence.Arith.CFT.Link
public import OAI.NumberTheory.Transcendence.Arith.Cyclo.Character
import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-! # Local linking

Simultaneous matching for all global characters: a fixed arithmetic Frobenius lift
can be linked to a uniformizer, and an inertia element linked to a local unit.
Cyclotomy imposes a strong constraint on such pairs.
-/

public section

namespace OAI.NumberTheory.Transcendence.Arith.CFT
open Local Place

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {p : ℕ} [Fact p.Prime]

lemma Link.cyclo {g : GK K} {x} (h : Link g x) :
    cycQ p g = Idele.cyclo p x := by
  let F : GK K →ₜ* ℤ_[p]ˣ := ⟨(cycQ p).comp (GK K).subtype,
    (continuous_cycQ p).comp continuous_subtype_val⟩
  let f : Idele K →ₜ* ℤ_[p]ˣ := ⟨_, Idele.continuous_cyclo p⟩
  have : TotallyDisconnectedSpace ℤ_[p]ˣ :=
    ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn (fun _ _ => Units.ext)
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  refine Char.eq_of_chars fun χ =>
    h (χ := χ.comp F.toMonoidHom F.continuous) (ψ := χ.heckeComp f (Idele.cyclo_diag p)) ?_
  have he : ∀ᶠ q : Nat.Primes in Filter.cofinite, q.val ≠ p := by
    filter_upwards [Filter.eventually_cofinite_ne (⟨p, Fact.out⟩ : Nat.Primes)]
      with _ hn hv using hn (Subtype.ext hv)
  filter_upwards [he] with q hq ι g hg y hy
  change χ (cycQ p g) = χ (Idele.cyclo p (Idele.single _ y))
  refine congrArg χ (Units.ext (Subtype.ext ?_))
  have hcyc : (cycQ p g).val = resCard K ι := by
    simpa only [Subgroup.coe_inv, inv_inv] using hg.cycQ_inv hq
  rw [Idele.cyclo_away (by simpa), hcyc, resCard_eq_absNorm, hy, zpow_one,
    PadicInt.coe_natCast]

lemma Link.norm_eq (ι : qbar →+* Qpbar p) (g : localGal K ι) {x}
    (h : Link (resK K ι g) (Idele.single (pPlace K ι).place x)) :
    ((cyc p g).val : ℚ_[p]) =
      ((finPlace K ι).asIdeal.absNorm : ℚ_[p]) ^ (finPlace K ι).ord x /
      Algebra.norm ℚ_[p] x.val := by
  rw [← cycQ_resQ ι]
  change ((cycQ p (resK K ι g)).val : ℚ_[p]) = _
  rw [h.cyclo]
  exact Idele.cyclo_p (pPlace K ι) x

variable [Reciprocity]

lemma exists_unit_link (v : FinPlace K) {g : GK K}
    (h : ∀ χ : GalChar K, χ.hecke.Unramified v → χ g = 1) :
    ∃ y ∈ v.place.subgroup, Link g (Idele.single _ y) := by
  have : CompactSpace v.place.subgroup :=
    isCompact_iff_compactSpace.mp (v.place.isCompact_subgroup (by simp))
  let e : GalChar K →* Char v.place.subgroup := {
    toFun χ := (χ.hecke.component v.place).restrict _
    map_one' := Char.ext (by simp [GalChar.hecke_one])
    map_mul' _ _ := Char.ext (by simp [GalChar.hecke_mul])
  }
  obtain ⟨y, hy⟩ := simultaneous (fun χ => Char.orderOf_pos χ) e
    ⟨Set.univ, isCompact_univ, fun x => ⟨x, trivial, fun _ => rfl⟩⟩
    (Char.eval g)
    (fun χ hχ => h χ (fun x hx => hχ ⟨x, hx⟩))
  exact ⟨y, y.prop, link_iff.mpr (fun χ => (hy χ).symm)⟩

variable (ι : qbar →+* Qpbar p)

lemma exists_link_inertia (g : localGal K ι) (hg : (g : GQp p) ∈ inertia p) :
    ∃ y ∈ (fin (finPlace K ι)).subgroup, Link (resK K ι g) (Idele.single _ y) :=
  exists_unit_link (finPlace K ι)
    (fun χ hχ => (χ.match_hecke.unramified_iff ι).mp hχ g hg)

lemma exists_link_frob {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) :
    ∃ y, (finPlace K ι).ord y = 1 ∧ Link g (Idele.single _ y) := by
  let v := finPlace K ι
  obtain ⟨g', hg'⟩ := exists_link_left (Idele.single _ v.uniformizer)
  obtain ⟨y, hy, h⟩ := exists_unit_link v (g := g * g'⁻¹) (fun χ hu => by
    have e : χ g' = χ g :=
      (hg' χ.match_hecke).trans ((hu.euler_eq.symm).trans (χ.match_hecke.euler ι hu hg))
    rw [map_mul, map_inv, e, mul_inv_cancel₀ (χ.ne_zero _)])
  refine ⟨y * v.uniformizer, ?_, ?_⟩
  · rw [v.ord_mul, Idele.mem_subgroup_ord.mpr hy, v.ord_uniformizer, zero_add]
  · rw [map_mul]
    simpa only [inv_mul_cancel_right] using h.mul hg'

omit [Reciprocity] in
lemma Link.zpow {g : GK K} {x} (h : Link g x) (n : ℤ) : Link (g ^ n) (x ^ n) :=
  fun _ _ hm => by rw [map_zpow, map_zpow, h hm]

lemma exists_link_degree (f i : localGal K ι)
    (hf : IsGeoFrob (f : GQp p)⁻¹ (resCard K ι)) (hi : (i : GQp p) ∈ inertia p) (n : ℤ) :
    ∃ y, (finPlace K ι).ord y = n ∧
      Link (resK K ι (f^n * i)) (Idele.single _ y) := by
  have hfK : IsGeoFrobK K ι (resK K ι f)⁻¹ := by
    rw [← map_inv]
    exact ⟨f⁻¹, ⟨(f⁻¹).prop, hf⟩, rfl⟩
  obtain ⟨π, hπ, h⟩ := exists_link_frob ι hfK
  obtain ⟨u, hu, hu'⟩ := exists_link_inertia ι i hi
  refine ⟨π ^ n * u, ?_, ?_⟩
  · rw [FinPlace.ord_mul, FinPlace.ord_zpow, hπ, Idele.mem_subgroup_ord.mpr hu,
      mul_one, add_zero]
  · rw [map_mul, map_mul, map_zpow, map_zpow]
    exact (h.zpow _).mul hu'

end OAI.NumberTheory.Transcendence.Arith.CFT
