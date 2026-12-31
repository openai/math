module

public import OAI.NumberTheory.Langlands.PlaceTower
public import OAI.NumberTheory.Langlands.SectorAPI
public import OAI.NumberTheory.Langlands.Place.Map

import OAI.NumberTheory.Langlands.LocalClosureEmbeddings
import OAI.NumberTheory.Langlands.Place.ExtendEmbedding
import OAI.NumberTheory.Langlands.LFieldCountable
import OAI.NumberTheory.Langlands.GeoDescent

/-!
# Completed embeddings along a place tower

Existence: choose compatible charts by induction. Covering relies on
density of the algebraic numbers.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.PlaceTower

open Analysis.Langlands

variable {E F G : GField}

abbrev Chart (E : GField) :=
  ∀ p : Nat.Primes, ∀ v : AbovePrime E p,
    {f : E →ₐ[ℚ] QpBar p // ∀ x : E, ‖f x‖ = v.val.toPlace.abv x}

def Extends (h : E ≤ F) (c : Chart E) (d : Chart F) : Prop :=
  ∀ {p} {v : AbovePrime E p} {w : AbovePrime F p},
    w.val.restrict (GField.incl h) = v.val →
    ∀ x, (d p w).val (GField.incl h x) = (c p v).val x

theorem extends_self {c d : Chart E} : Extends le_rfl c d ↔ c = d := by
  simp only [Extends, GField.incl, LField.incl_refl, FinPlace.restrict_id, RingHom.id_apply]
  constructor
  · intro h
    exact funext fun p => funext fun v => Subtype.ext (DFunLike.ext _ _ (fun x => (h rfl x).symm))
  · rintro rfl p v w he
    cases Subtype.ext he
    exact fun x => rfl

theorem Extends.trans {h : E ≤ F} {k : F ≤ G} {c : Chart E} {d : Chart F} {f : Chart G}
    (a : Extends h c d) (b : Extends k d f) : Extends (h.trans k) c f := by
  intro p v w e x
  let u : AbovePrime F p := ⟨w.val.restrict (GField.incl k), (FinPlace.p_restrict ..).trans w.2⟩
  have hv : u.val.restrict (GField.incl h) = v.val := by
    simp only [u, ← FinPlace.restrict_comp, GField.incl, LField.incl_comp_incl]
    exact e
  rw [← a hv, ← b (w := w) rfl]
  simp only [GField.incl, LField.incl_incl]

theorem chart_nonempty (E : GField) : Nonempty (Chart E) := by
  refine ⟨fun p v => ?_⟩
  have he : ‖(p.val : v.val.Comp)‖ = (p.val : ℝ)⁻¹ := by
    simpa only [FinPlace.resChar_comp, v.2] using norm_resChar v.val.Comp
  letI := normedAlgebraOfIsometry _ (isometry_padicHom _ he)
  haveI := LocalFld.finiteDimensional ℚ_[p.val] v.val.Comp
  let t : v.val.Comp →ₐ[ℚ_[p.val]] QpBar p := IsAlgClosed.lift
  exact ⟨(t.toRingHom.comp (algebraMap E _)).toRatAlgHom, fun x =>
    ((isometry_of_isAlgebraic t).norm_map_of_map_zero (map_zero _) _).trans (Place.norm_algebraMap _ x)⟩

theorem exists_extend (h : E ≤ F) (c : Chart E) : ∃ d, Extends h c d := by
  have aux (p) (w : AbovePrime F p) :
      ∃ f : F →ₐ[ℚ] QpBar p, (∀ x, ‖f x‖ = w.val.toPlace.abv x) ∧
        ∀ v, w.val.restrict (GField.incl h) = v.val → ∀ x, f (GField.incl h x) = (c p v).val x := by
    let v : AbovePrime E p := ⟨w.val.restrict (GField.incl h), (FinPlace.p_restrict ..).trans w.2⟩
    obtain ⟨g, hg, eg⟩ := v.val.toPlace.exists_extend_bar (c p v).val.toRingHom (c p v).property
    have hv : w.val.toPlace.restrict (GField.incl h) = v.val.toPlace := rfl
    obtain ⟨τ, hτ, eτ⟩ := Place.exists_extend_comp _ hv g hg
    refine ⟨(τ.comp (algebraMap F _)).toRatAlgHom, fun x =>
      (hτ.norm_map_of_map_zero (map_zero _) _).trans (Place.norm_algebraMap _ x), ?_⟩
    intro v' hv' x
    obtain rfl : v' = v := Subtype.ext hv'.symm
    change τ (algebraMap F _ _) = _
    rw [← Place.map_algebraMap _ hv, eτ, eg]
    rfl
  choose f hf ef using aux
  exact ⟨fun p v => ⟨f p v, hf p v⟩, fun e => ef _ _ _ e⟩

theorem Extends.symm {h : E ≤ F} {k : F ≤ E} {c : Chart E} {d : Chart F}
    (a : Extends h c d) : Extends k d c := by
  obtain rfl := le_antisymm h k
  exact extends_self.mpr (extends_self.mp a).symm

public theorem exists_of_chain (K : ℕ → GField) (h : Monotone K)
    (hc : ∀ F, ∃ n, F ≤ K n) : ∃ T : PlaceTower, T.K = K := by
  let c : ∀ n, Chart (K n) := Nat.rec (chart_nonempty _).some
    (fun n x => (exists_extend (h n.le_succ) x).choose)
  have hc' {m n} (hmn : m ≤ n) : Extends (h hmn) (c m) (c n) := by
    induction hmn with
    | refl => exact extends_self.mpr rfl
    | @step n _ ih => exact ih.trans (exists_extend (h n.le_succ) (c n)).choose_spec
  have aux (E) : ∃ d : Chart E, ∀ n (e : K n = E), Extends e.le (c n) d := by
    by_cases him : E ∈ Set.range K
    · obtain ⟨m,rfl⟩ := him
      refine ⟨c m, fun n e => ?_⟩
      rcases le_total n m with g | g
      · exact hc' g
      · exact Extends.symm (hc' g)
    · exact ⟨(chart_nonempty E).some, fun n e => (him ⟨_,e⟩).elim⟩
  choose d hd using aux
  have deq (n) : c n = d (K n) := extends_self.mp (hd _ n rfl)
  simp only [deq] at hc'
  refine ⟨⟨K, h, hc, ?_, fun E _ v => (d E _ v).val, fun E _ v => (d E _ v).property,
    fun hmn _ _ g => hc' hmn g⟩, rfl⟩
  intro x
  obtain ⟨E,y,rfl⟩ := GField.exists_emb x
  obtain ⟨n,hn⟩ := hc E
  exact ⟨n, _, GField.emb_incl hn y⟩

open Filter

public instance : Nonempty PlaceTower := by
  obtain ⟨K,h,hc⟩ := exists_seq_monotone_tendsto_atTop_atTop GField
  exact ⟨(exists_of_chain K h (fun E => (hc.eventually (eventually_ge_atTop E)).exists)).choose⟩

public section

variable (T : PlaceTower) (E : GField) {p : Nat.Primes} (v : AbovePrime E p)

/-- Extension of `cast` to the completion. -/
def castComp : v.val.Comp →+* QpBar p :=
  (v.val.toPlace.exists_extend_bar (T.cast E v).toRingHom (T.norm_cast E v)).choose

lemma isometry_castComp : Isometry (T.castComp E v) :=
  (v.val.toPlace.exists_extend_bar (T.cast E v).toRingHom (T.norm_cast E v)).choose_spec.1

@[simp] lemma castComp_algebraMap (x : E) : T.castComp E v (algebraMap E _ x) = T.cast E v x :=
  (v.val.toPlace.exists_extend_bar (T.cast E v).toRingHom (T.norm_cast E v)).choose_spec.2 x

lemma compat_comp {m n} (h : m ≤ n) {v : AbovePrime (T.K m) p} {w : AbovePrime (T.K n) p}
    (hv : w.val.restrict (T.incl h) = v.val) (x : v.val.Comp) :
    T.castComp _ w
      (Place.map (w := w.val.toPlace) (T.incl h) (congrArg Place.finite hv) x) =
      T.castComp _ v x := by
  refine v.val.toPlace.comp_ext ((T.isometry_castComp _ w).continuous.comp (Place.continuous_map ..))
    (T.isometry_castComp _ v).continuous ?_ x
  intro y
  erw [Function.comp_apply, Place.map_algebraMap, castComp_algebraMap, castComp_algebraMap]
  exact T.compat h hv y

lemma mem_range_castComp (g : E →ₐ[ℚ] QpBar p) (x : E) :
    g x ∈ Set.range (T.castComp E v) := by
  let := (T.cast E v).toAlgebra
  let e := Normal.algHomEquivAut ℚ (QpBar p) E
  refine ⟨algebraMap E _ (e g x), ?_⟩
  rw [castComp_algebraMap]
  exact DFunLike.congr_fun (e.symm_apply_apply g) x

lemma eventually_cover (L : IntermediateField ℚ_[p.val] (QpBar p)) [FiniteDimensional ℚ_[p.val] L] :
    ∀ᶠ n in atTop, ∀ v : AbovePrime (T.K n) p, (L : Set _) ⊆ Set.range (T.castComp (T.K n) v) := by
  let g : AlgClosure ℚ →ₐ[ℚ] QpBar p := IsAlgClosed.lift
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := QpBar.exists_adjoin_of_dense L
    (QpBar.denseRange_algClosure g.toRingHom)
  obtain ⟨m,y,rfl⟩ := T.cover x
  filter_upwards [eventually_ge_atTop m] with n hn v
  intro z hz
  refine QpBar.adjoin_subset_range (T.isometry_castComp _ v) ?_ (hx hz)
  rw [← T.incl_emb hn y]
  exact T.mem_range_castComp (T.K n) v (g.comp (T.K n).emb.toRatAlgHom) _

end
end OAI.NumberTheory.Langlands.PlaceTower

namespace OAI.NumberTheory.Langlands.Base

variable (B : Base) [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
  (p : Nat.Primes) (e : (B.prime p).Eval) (T : PlaceTower)

/-- The path determined by an evaluation. -/
@[expose] public def path : T.Path p where
  place n := ⟨B.sector p e (T.K n), B.p_sector ..⟩
  restrict _ := B.restrict_sector _ _ _

end OAI.NumberTheory.Langlands.Base
