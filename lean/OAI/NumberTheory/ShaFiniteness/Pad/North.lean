module

public import OAI.NumberTheory.ShaFiniteness.Pad.API
import OAI.NumberTheory.RankCircuits.XL.North.Spot
import OAI.NumberTheory.RankCircuits.XL.Seed.Approx

/-!
# XL bridge for ramification

Use OAI.NumberTheory.RankCircuits.XL.North to import the unramified norm bound, a
uniformizer theorem and a bound for the number of embeddings inducing
a fixed residue map.

The latter argument uses Spot's counting formula, residue cardinality
(`spot_exponent`) and Frobenius-translation trick (as in Spot's `wraps`);
we need an upper bound directly on a *residue* fiber rather than an
inertia orbit count.
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes}

open XL.North

private def qe (p : Nat.Primes) : QL p ≃ₐ[ℚ_[p.val]] PadicAlgCl p.val :=
  IsAlgClosure.equiv _ _ _

private def j (p : Nat.Primes) : QL p →ₐ[ℚ_[p.val]] Cp p :=
  (IsScalarTower.toAlgHom _ _ _).comp (qe p).toAlgHom


private lemma j_norm (x : QL p) : ‖j p x‖ = ‖x‖ := by
  change ‖algebraMap _ _ (qe p x)‖ = _
  rw [norm_algebraMap, norm_one, mul_one, NormedAlgebra.norm_eq_spectralNorm ℚ_[p.val],
      NormedAlgebra.norm_eq_spectralNorm ℚ_[p.val]]
  simp [spectralNorm]

private lemma j_lift {e : Pad p} {x : ℂ} (hx : x ∈ padAlg e) : ∃ y, j p y = e x := by
  obtain ⟨z,hz⟩ := exists_coe_padicAlgCl (mem_padAlg.mp hx)
  obtain ⟨y,rfl⟩ := (qe p).surjective z
  exact ⟨y,hz⟩

public lemma ur_le (e : Pad p) : ur e ≤ padAlg e := by
  refine sup_le (padQ_le e) (adjoin_le_iff.mpr ?_)
  rintro x ⟨m,hm,hx⟩
  have h : 0 < m := Nat.pos_of_ne_zero fun h => hm (h ▸ dvd_zero _)
  exact alg_le_padAlg e (mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow h (by rw [hx]; exact isAlgebraic_one)))

public lemma root_mem_ur (e : Pad p) {x : ℂ} {m : ℕ} (hm : ¬ p.val ∣ m)
    (hx : x ^ m = 1) : x ∈ ur e :=
  (show adjoin ℚ _ ≤ ur e from le_sup_right) (subset_adjoin _ _ ⟨m,hm,hx⟩)

public lemma ur_bound {e : Pad p} {x : ℂ} (hx : x ∈ ur e) (hn : ‖e x‖ < 1) :
    ‖e x‖ ≤ (p.val : ℝ)⁻¹ := by
  let F := fixedField (XL.North.inertia p)
  have h : ur e ≤ (((F.map (j p)).restrictScalars ℚ).comap e.toRingHom.toRatAlgHom) := by
    refine sup_le ?_ (adjoin_le_iff.mpr ?_)
    · rintro _ ⟨z,rfl⟩
      exact ⟨_, F.algebraMap_mem z, ((j p).commutes z).trans (apply_padMap e z).symm⟩
    rintro z ⟨m,hm,hz⟩
    obtain ⟨y,hy⟩ := j_lift (ur_le e (root_mem_ur _ hm hz))
    have hy' : y ^ m = 1 := (j p).injective (show j p _ = j p _ by
      rw [map_pow, hy, ← map_pow, hz, map_one, map_one])
    exact ⟨y, (mem_fixedField_iff ..).mpr (fun g hg => inertia_root p hg hy' hm), hy⟩
  obtain ⟨y,hy,he⟩ := h hx
  change j p y = e x at he
  rw [← he, j_norm] at hn ⊢
  exact (unram_bound ((mem_fixedField_iff ..).mp hy) hn).trans_eq (norm_p p)


public lemma residue_lift {e : Pad p} {x : ℂ} (hx : x ∈ padAlg e) (hi : ‖e x‖ ≤ 1) :
    ∃ z ∈ ur e, ‖e (x - z)‖ < 1 := by
  rcases hi.lt_or_eq with hi'|hi'
  · exact ⟨0, zero_mem _, by simpa⟩
  obtain ⟨y,hy⟩ := j_lift hx
  rw [← hy, j_norm] at hi hi'
  have hy0 := (small_ne_zero p).mpr hi'
  obtain ⟨n,hn,h⟩ := residue_torsion p hy0
  obtain ⟨z,hz,hzn⟩ := lift_root p h hn
  refine ⟨e.symm (j p z), root_mem_ur e hn ?_, ?_⟩
  · rw [← map_pow, ← map_pow, hzn, map_one, map_one]
  rw [map_sub, e.apply_symm_apply, ← hy, ← map_sub, j_norm]
  exact (small_eq_iff p hi ((small_ne_zero p).mp (hz ▸ hy0)).le).mp hz.symm

public lemma residue {e : Pad p} {g : AutC} (hg : g ∈ OAI.NumberTheory.ShaFiniteness.inertia e)
    {x : ℂ} (hx : x ∈ padAlg e) (hi : ‖e x‖ ≤ 1) :
    ‖e (g x - x)‖ < 1 := by
  obtain ⟨z,hz,h⟩ := residue_lift hx hi
  rw [show g x - x = g (x - z) - (x - z) by rw [map_sub, (show Fixes g _ from hg) z hz]; ring, map_sub]
  rw [sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
  rw [(fixes_padQ_of_inertia hg).pad_norm (sub_mem hx (ur_le e hz)), norm_neg, max_self]
  exact h


open XL.Seed XL.North.Neck
variable {K : Type} [Field K] [NumberField K]

private def push (p : Nat.Primes) (a : Emb K) : FinEmb K p :=
  (j p).toRingHom.comp (here p a)


private lemma surj : Function.Surjective (push (K := K) p) :=
  ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => Emb.ext fun x =>
      (via p).injective ((j p).injective (DFunLike.congr_fun h x)),
      (Emb.card K).trans (Embeddings.card K (Cp p)).symm⟩).2

open scoped Classical in
@[expose] public def cluster (v : FinEmb K p) : Finset (FinEmb K p) :=
  Finset.univ.filter fun w => ∀ x : 𝓞 K, ‖w x - v x‖ < 1

public lemma mem_cluster {v w : FinEmb K p} :
    w ∈ cluster v ↔ ∀ x : 𝓞 K, ‖w x - v x‖ < 1 := by
  simp [cluster]

private lemma cluster_bound (a : Emb K) :
    (cluster (push p a)).card ≤ (label p a).e := by
  obtain ⟨φ,hφ⟩ := exists_froben p
  let c := cluster (push p a)
  choose b hb using fun w : c => surj w.val
  have sb (w : c) : spot p (b w) = spot p a := by
    refine RingHom.ext fun x => ?_
    rw [spot_eq, spot_eq, small_eq_iff p (bound_here ..) (bound_here ..), ← j_norm, map_sub]
    change ‖push p (b w) _ - _‖ < 1
    rw [hb]
    exact mem_cluster.mp w.property x
  let v := label p a
  have lb (w : c) : label p (b w) = label p a := by
    ext; rw [label_ideal, label_ideal, sb]
  let s := {x : Emb K | label p x = v}
  let f (t : c × Fin v.f) : s :=
    ⟨loc p (φ ^ t.2.val) • b t.1, (label_smul ..).trans (lb _)⟩
  have hit (t) (x : 𝓞 K) : spot p (f t) x = spot p a x ^ p.val ^ t.2.val := by
    dsimp only [f]
    rw [spot_smul, sb, map_pow, (air_eq_drift p).mpr hφ, drift_pow]
  have hf : Function.Injective f := by
    rintro ⟨w,i⟩ ⟨z,k⟩ h
    obtain rfl : i = k := Fin.ext (spot_exponent p a i.isLt k.isLt fun x =>
      (hit (w,i) x).symm.trans (h.symm ▸ hit (z,k) x))
    have he : b w = b z := smul_left_cancel _ (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (by rw [← hb w, ← hb z, he])) rfl
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_finsetCard, Nat.card_coe_set_eq] at hc
  rw [show s.ncard = _ from count p _ (prime_label p a)] at hc
  exact Nat.le_of_mul_le_mul_right hc v.f_pos

public lemma exists_uniform_aux (v : FinEmb K p) :
    ∃ x : K, ∃ n ≥ (cluster v).card, ‖v x‖ ^ n = (p.val : ℝ)⁻¹ := by
  obtain ⟨a,rfl⟩ := surj v
  obtain ⟨x,h0,hx⟩ := V.exists_at (label p a) 1
  refine ⟨x,_,cluster_bound a,?_⟩
  change ‖j p (here p a x)‖ ^ _ = _
  rw [j_norm, norm_pow_p p a h0, show (label p a).ord x = 1 from hx, zpow_one, norm_p]

end OAI.NumberTheory.ShaFiniteness.Ram
