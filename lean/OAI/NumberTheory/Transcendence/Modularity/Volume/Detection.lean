module

public import OAI.NumberTheory.Transcendence.Modularity.Volume.Height
public import OAI.NumberTheory.Transcendence.Modularity.Classicality.Spec
public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeClassical
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Exclusion
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Dimension

/-!
# Mixed Hecke row detection

For fixed weight, eigenforms at all levels have linearly independent
good-index coefficient systems. After depleting all the bad primes at
a fixed level multiple, the mixed-weight criterion
`Classicality.Detection` separates all entries simultaneously.
-/

noncomputable section

open Nat (Primes)
open Filter

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Newform

variable {m N : ℕ}

/-- Good indices detect a newform at given weight (level unrestricted). -/
private theorem good_ext {f g : Newform m}
    (h : ∀ᶠ n in good, f.a n = g.a n) : f = g := by
  obtain ⟨B, hB, h⟩ := good_iff.mp h
  apply strong
  filter_upwards [eventually_coprime hB] with p hp pr
  have h₁ := h p pr.pos (hp pr).symm
  have h₂ := h (p^(0+2)) (pow_pos pr.pos _) ((hp pr).symm.pow_right _)
  rw [ppow f pr, ppow g pr, pow_zero, a_one, a_one, zero_add, pow_one, h₁] at h₂
  have ep : (p : ℂ)^(m+1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast pr.ne_zero)
  exact ⟨h₁, by simpa [ep] using h₂⟩

/--
Good coefficients are linearly independent even as germs.
Use multiplicativity for coprime dilation to shorten a relation.
-/
private theorem good_linearIndependent {I : Type*} (v : I → Newform m)
    (hv : Function.Injective v) (s : Finset I) (b : I → ℂ)
    (h : ∀ᶠ n in good, ∑ i ∈ s, b i * (v i).a n = 0) :
    ∀ i ∈ s, b i = 0 := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => simp
  | @insert j s hj ih =>
    obtain ⟨B, hB, bh⟩ := good_iff.mp h
    have aux (t : ℕ) (ht : 0 < t) (hc : B.Coprime t) :
        ∀ i ∈ s, b i * ((v i).a t - (v j).a t) = 0 := by
      apply ih
      have hm : ∀ᶠ n in good, ∀ i ∈ insert j s, (v i).a (t*n) = (v i).a t * (v i).a n := by
        rw [eventually_all_finset]
        intro i _
        have g := (v i).goodEigen
        exact g.like g (v i).a_one t ht
      have hz : ∀ᶠ n in good, ∑ i ∈ insert j s, b i * (v i).a (t*n) = 0 :=
        good_iff.mpr ⟨B, hB, fun n hn cn => bh _ (by positivity) (hc.mul_right cn)⟩
      filter_upwards [hm, hz, h] with n hm hz hn
      let term i := b i * ((v i).a t - (v j).a t) * (v i).a n
      change ∑ i ∈ s, term i = 0
      calc
        _ = ∑ i ∈ insert j s, term i := by
          rw [Finset.sum_insert hj, show term j = 0 by simp [term], zero_add]
        _ = ∑ i ∈ insert j s, (b i * (v i).a (t*n) - (v j).a t * (b i * (v i).a n)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hm i hi]
          dsimp [term]
          ring
        _ = 0 := by rw [Finset.sum_sub_distrib, hz, ← Finset.mul_sum, hn]; ring
    have hs (i) (hi : i ∈ s) : b i = 0 := by
      by_contra nz
      suffices i = j from hj (this ▸ hi)
      exact hv (good_ext <| good_iff.mpr ⟨B, hB, fun t ht hc =>
        sub_eq_zero.mp ((mul_eq_zero.mp (aux t ht hc i hi)).resolve_left nz)⟩)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have e := bh 1 one_pos (by simp)
      rw [Finset.sum_insert hj,
        Finset.sum_eq_zero (by intros j hj; rw [hs j hj, zero_mul]), a_one] at e
      simpa using e
    · exact hs i hi

variable [NeZero N]

open scoped Classical in
/-- Deplete indices not coprime to `N`. -/
public def depleted (f : Newform m) (h : f.level ∣ N) : Forms m (N * N^2) :=
  ∑ r ∈ Finset.univ.filter (fun r : ZMod N => IsUnit r), pick r (raise h f.form)

public theorem coeff_depleted (f : Newform m) (h : f.level ∣ N) (n : ℕ) :
    coeff (f.depleted h) n = if n.Coprime N then f.a n else 0 := by
  classical
  rw [← coeffLinear_apply, depleted, map_sum]
  simp only [coeffLinear_apply, coeff_pick]
  rw [Finset.sum_ite_eq _ _ (fun _ => _)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.isUnit_iff_coprime]
  rfl

public theorem depleted_linearIndependent (m N : ℕ) [NeZero N] :
    LinearIndependent ℂ (fun f : {f : Newform m // f.level ∣ N} => f.val.depleted f.property) := by
  rw [linearIndependent_iff']
  intro s b h
  apply good_linearIndependent Subtype.val Subtype.val_injective
  refine good_iff.mpr ⟨N, NeZero.pos N, fun n _ hc => ?_⟩
  have := congrArg (coeffLinear _ _ n) h
  simpa only [map_sum, map_smul, map_zero, coeffLinear_apply, coeff_depleted, ite_eq_left hc.symm,
    smul_eq_mul] using this

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Newform

namespace OAI.NumberTheory.Transcendence.Modularity.Volume

open MixedTate.Modular
open Classicality

private abbrev Shape (D : ℕ) := Fin (D+1) × Fin (D+1)

/-- Mixed-weight container. -/
private abbrev Space (D M : ℕ) := ∀ s : Shape D, Weight.Forms s.1 M

variable {D M N : ℕ}

private def index (e : Entry.box D N) :
    Σ s : Shape D, {f : NF s.1 // f.level ∣ N} :=
  ⟨⟨⟨_, Nat.lt_succ_of_le e.property.1⟩, ⟨_, Nat.lt_succ_of_le e.property.2.1⟩⟩,
    ⟨e.val.f, e.property.2.2⟩⟩

private theorem index_injective : Function.Injective (@index D N) := by
  intro e e' h
  apply Subtype.ext
  exact congrArg (fun s : Σ s : Shape D, {f : NF s.1 // f.level ∣ N} =>
    (⟨s.1.1, s.1.2, s.2.val⟩ : Entry)) h

private def row [NeZero N] (e : Entry.box D N) : Space D (N * N^2) :=
  Pi.single (index e).1 (e.val.f.depleted e.property.2.2)

private theorem row_li (D N : ℕ) [NeZero N] : LinearIndependent ℂ (@row D N _) :=
  (Pi.linearIndependent_single
    (fun (s : Shape D) (f : {f : NF s.1 // f.level ∣ N}) => f.val.depleted f.property)
    (fun _ => Weight.Newform.depleted_linearIndependent _ _)).comp _ index_injective

open MixedTate.Elliptic Module CongruenceSubgroup in
public theorem count_box (N : ℕ) [NeZero N] :
    ∃ C : ℕ, ∀ D : ℕ, (Entry.box D N).Finite ∧ (Entry.box D N).ncard ≤ C * (D+1)^3 := by
  obtain ⟨C, hC⟩ := dim_CuspForm (Gamma1 (N * N^2))
  refine ⟨C * 3, fun D => ?_⟩
  have (s : Shape D) : FiniteDimensional ℂ (Weight.Forms s.1 (N * N^2)) :=
    finiteDim_CuspForm _ _
  have h := row_li D N
  have := h.finite
  have := Fintype.ofFinite (Entry.box D N)
  refine ⟨Set.toFinite _, ?_⟩
  rw [← Set.fintypeCard_eq_ncard]
  calc
    _ ≤ finrank ℂ (Space D (N * N^2)) := h.fintype_card_le_finrank
    _ ≤ ∑ _s : Shape D, C * (3 * (D+1)) := by
      rw [finrank_pi_fintype]
      refine Finset.sum_le_sum fun s _ => ?_
      have h := hC (s.1.val+2)
      push_cast at h
      exact h.trans (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Shape, Fintype.card_prod, Fintype.card_fin,
        smul_eq_mul]
      ring

private def sample (n : ℕ) : Space D M →ₗ[ℂ] ℂ where
  toFun f := ∑ s, (n : ℂ)^(s.2 : ℕ) * Weight.coeffLinear _ _ n (f s)
  map_add' := by intros; simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' := by intros; simp only [Pi.smul_apply, map_smul, mul_smul_comm, Finset.smul_sum,
    RingHom.id_apply]

private theorem sample_single (n : ℕ) (s : Shape D) (f : Weight.Forms s.1 M) :
    sample n (Pi.single s f : Space D M) = (n : ℂ)^(s.2 : ℕ) * coeff f n := by
  rw [sample, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_eq_single s]
  · rw [Pi.single_eq_same, Weight.coeffLinear_apply]
  · intro t _ ht; rw [Pi.single_eq_of_ne ht, map_zero, mul_zero]
  · simp

private theorem sample_row [NeZero N] (n : ℕ) (e : Entry.box D N) :
    sample n (row e) = if n.Coprime N then e.val.a n else 0 := by
  erw [row, sample_single]
  change (n : ℂ)^e.val.i * coeff (e.val.f.depleted e.property.2.2) n = _
  rw [Weight.Newform.coeff_depleted]
  split <;> first | rfl | rw [mul_zero]

variable [Detection]

private theorem sample_inj (M : ℕ) [NeZero M] :
    ∃ C : ℕ, ∀ D (f : Space D M), (∀ n ≤ C * (D+1)^8, sample n f = 0) → f = 0 := by
  obtain ⟨C, h⟩ := Detection.level1 M
  refine ⟨C, fun D f hf => ?_⟩
  let g (m j : ℕ) : Weight.Forms m M := if hm : m < D+1 then
    if hj : j < D+1 then f (⟨m, hm⟩, ⟨j, hj⟩) else 0
    else 0
  have ge (m j : Fin (D+1)) : g m j = f (m,j) := by simp only [g, dite_eq_left m.isLt, dite_eq_left j.isLt]
  funext s
  rw [← Prod.eta s, ← ge]
  refine h D g ?_ s.1 (by omega) s.2 (by omega)
  intro n hn
  rw [← hf n hn]
  simp only [Finset.sum_range, ge, sample, LinearMap.coe_mk, AddHom.coe_mk, Shape,
    Fintype.sum_prod_type, Weight.coeffLinear_apply]

public theorem box_linearIndependent (N : ℕ) [NeZero N] :
    ∃ C : ℕ, ∀ D : ℕ,
      LinearIndependent ℂ
        (fun (e : Entry.box D N)
            (n : {n : ℕ // 0 < n ∧ n.Coprime N ∧ n ≤ C * (D+1)^8}) =>
          e.val.a n) := by
  obtain ⟨C, hC⟩ := sample_inj (N * N^2)
  refine ⟨C, fun D => linearIndependent_iff'.mpr fun s b h => ?_⟩
  apply linearIndependent_iff'.mp (row_li D N)
  apply hC
  intro n hn
  simp only [map_sum, map_smul, sample_row]
  split_ifs with hc
  · obtain rfl | hp := Nat.eq_zero_or_pos n
    · simp [Entry.a_zero]
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using
      congrFun h ⟨n, hp, hc, hn⟩
  · simp

end OAI.NumberTheory.Transcendence.Modularity.Volume

namespace OAI.NumberTheory.Transcendence.Modularity

open MixedTate

public theorem Coeff.assemblyStep [Modular.Weight.Integrality]
    [Classicality.Detection] : Coeff where
  integral f n := Modular.Weight.Integrality.a_int f n
  strong {e e'} h := by
    obtain ⟨s, hs⟩ := mem_cofinite.mp h |>.exists_finset_coe
    let N := e.f.level * e'.f.level * ∏ q ∈ s, (q : ℕ)
    have : NeZero N :=
      ⟨mul_ne_zero (mul_ne_zero e.f.positive.ne' e'.f.positive.ne')
        (Finset.prod_ne_zero_iff.mpr fun q _ => q.property.ne_zero)⟩
    let D := e.m + e.i + e'.m + e'.i
    have he : e ∈ Entry.box D N :=
      ⟨by omega, by omega, dvd_mul_of_dvd_left (dvd_mul_right _ _) _⟩
    have he' : e' ∈ Entry.box D N :=
      ⟨by omega, by omega, dvd_mul_of_dvd_left (dvd_mul_left _ _) _⟩
    obtain ⟨C, hC⟩ := Volume.box_linearIndependent N
    suffices (⟨e, he⟩ : Entry.box D N) = ⟨e', he'⟩ from congrArg Subtype.val this
    refine (hC D).injective ?_
    funext n
    apply Entry.a_eq
    intro q hq
    have : q ∉ s := by
      intro hmem
      apply q.property.coprime_iff_not_dvd.mp (n.property.2.1.of_dvd_left hq)
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hmem) _
    exact not_not.mp (fun h => this (hs.ge h))

end OAI.NumberTheory.Transcendence.Modularity
