module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Feed
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model
public import OAI.NumberTheory.Langlands.WeightMonodromy.AwayTheorem
public import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Expansion
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Signal
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.Range
import OAI.NumberTheory.Langlands.FinPlace.GlobalCyclo
import OAI.NumberTheory.Langlands.GeoDescent
import OAI.NumberTheory.Langlands.FRep.TateRamification
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.ClearWeight
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Height

/-!
# Arithmetic source
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source

open Filter
open scoped Topology ComplexConjugate
open FRep WeightMonodromy

variable {ℓ : ℕ} [Fact ℓ.Prime]

open Module.End

lemma ss_iso {k H : Type} [Field k] [Group H] {X Y : FRep k H}
    (i : X.Iso Y) (g : H) (h : IsSemisimple (X.ρ g)) : IsSemisimple (Y.ρ g) := by
  obtain ⟨e⟩ := i
  refine isSemisimple_of_squarefree_aeval_eq_zero ?_ (minpoly.aeval _ _)
  rw [← show (e.toLinearEquiv.conjAlgEquiv k) (X.ρ g) = Y.ρ g from e.conj_apply_self g,
    minpoly.algEquiv_eq]
  exact h.minpoly_squarefree

variable {X : FRep (QpBar ℓ) G}

set_option backward.isDefEq.respectTransparency.types false in
lemma enumerate (σ : A →+* ℂ) (L : Multiset A) (h : ∀ z ∈ L, ‖σ z‖ = 1)
    {n : ℕ} (hn : L.card = n) :
    ∃ u : Fin n → ℂ, (∀ i, ‖u i‖ = 1) ∧ ∀ t : ℤ, ∑ i, u i ^ t =
      (L.map (fun z ↦ σ z ^ t)).sum := by
  subst n
  induction L using Multiset.induction with
  | empty => exact ⟨fun _ ↦ 1, by simp⟩
  | cons z L ih =>
    rw [Multiset.card_cons]
    obtain ⟨u, hu, e⟩ := ih (fun y hy ↦ h _ (by simp [hy]))
    refine ⟨Fin.cons (σ z) u, ?_, fun t ↦ ?_⟩
    · intro i
      cases i using Fin.cases
      · simpa using h z (by simp)
      · simpa using hu _
    · simp [Fin.sum_univ_succ, e]

lemma swell_pos (w p) : 0 < swell w p := Real.exp_pos _

lemma choose_boost (σ : A →+* ℂ) (w p) :
    ∃ b : A, σ b = swell w p ∧ b ^ 2 = (p.val : A) ^ w := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq ((p.val : A) ^ w) (show 0 < 2 by decide)
  have : σ b ^2 = (swell w p : ℂ) ^ 2 := by
    rw [← map_pow, hb, ← Complex.ofReal_pow, swell_sq]
    simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with e | e
  · exact ⟨b, e, hb⟩
  · exact ⟨-b, by rw [map_neg, e, neg_neg], by rwa [neg_sq]⟩

-- For convenience our model carries multisets even at the leftover primes
-- (not reflecting any actual representations there).
lemma fallback (w n : ℕ) (b : Nat.Primes → A)
    (hsq : ∀ p, b p ^ 2 = (p.val : A) ^ w)
    (U : Set Nat.Primes) (hu : U ∈ cofinite) :
    ∀ᶠ E : LField in atTop, ∀ p ∈ Uᶜ,
      Notes n E (b p) (Multiset.replicate n 1) := by
  have f : Uᶜ.Finite := hu
  rw [eventually_all_finite f]
  intro p _
  have int : IsIntegral ℤ (b p) := .of_pow (n := 2) (by decide)
    (by rw [hsq]; exact (isIntegral_natCast _).pow _)
  filter_upwards [LField.eventually_mem_subfield (b p)] with E h
  constructor
  · simp
  · intro g hg
    obtain ⟨z, hz⟩ := LField.mem_subfield.mp h
    simp [raw, ← hz, hg]
  · intro σ z hz
    rw [(Multiset.mem_replicate.mp hz).2]; simp
  · intro z hz
    simpa [(Multiset.mem_replicate.mp hz).2]

variable [PeriodRings]

open WeilDegree LocalWeil in
lemma fss [LocalWDData] [LocalWDTheory] [AwayTheorem]
    (h : X.Geometric) (hs : X.Simple) (v : FinPlace ℚ) (hv : X.Good v) :
    IsSemisimple (X.ρ v.aFrob) := by
  let w := frob (LocalWeil v.Comp)
  let a := toGalois _ w
  let b := AbsGal.aFrob v.Comp
  have hm : a * b⁻¹ ∈ AbsGal.inertia v.Comp := by
    rw [AbsGal.mem_inertia, map_mul, map_inv, mul_inv_eq_one,
      ← Multiplicative.toAdd.injective.eq_iff, degree_toGalois, ← deg_eq]
    simp [w, b]
  have eq : (X.loc v).ρ a = (X.loc v).ρ b := by
    calc
      _ = (X.loc v).ρ (a * b⁻¹) * (X.loc v).ρ b := by rw [← map_mul, inv_mul_cancel_right]
      _ = _ := by rw [hv.2 _ hm, one_mul]
  change IsSemisimple ((X.loc v).ρ b)
  rw [← eq]
  exact ss_iso (h.wd_iso_of_good hv) w ((AwayTheorem.away h hs).fss _ hv.1)

omit [PeriodRings] in
lemma with_i (σ : A →+* ℂ) :
    ∀ᶠ E : LField in atTop, ∃ x, σ (E.emb x) = Complex.I := by
  obtain ⟨z, e⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : A) (show 0 < 2 by decide)
  filter_upwards [LField.eventually_mem_subfield z] with E h
  obtain ⟨x, rfl⟩ := LField.mem_subfield.mp h
  have : σ (E.emb x) ^ 2 = Complex.I ^ 2 := by rw [← map_pow, e]; simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h | h
  · exact ⟨x, h⟩
  · exact ⟨-x, by simp [h]⟩

variable [LocalWDData] [AwayTheorem] {ι : QpBar ℓ ≃+* ℂ}

-- Spectrum over ℚ̄, using b to normalize. The *raw* multiset is invariant.
lemma all_notes (h : X.Geometric) (hs : X.Simple) (he : X.Effective)
    (w : ℕ) (hw : X.arithWeight = w)
    (j : A →+* QpBar ℓ) (b : Nat.Primes → A) (hsq : ∀ p, b p ^ 2 = (p.val : A) ^ w) :
    ∀ᶠ E : LField in atTop, ∀ v : FinPlace ℚ, X.Good v →
      ∃ L, Notes X.dim E (b v.p) L ∧ (raw (b v.p) L).map j = X.aFrobRoots v := by
  have gp := AwayTheorem.away h hs
  obtain ⟨F, hF, t⟩ := gp.field j
  filter_upwards [eventually_ge_atTop (⟨F, hF⟩ : LField)] with E hE
  intro v hv
  have roots := t v hv
  have bn : b v.p ≠ 0 := fun e => by
    have : (v.p.val : A) ^ w ≠ 0 := pow_ne_zero _ (by exact_mod_cast v.p.prop.pos.ne')
    simp [← hsq, e] at this
  obtain ⟨L, e, _⟩ := roots j (fun _ _ ↦ rfl)
  have mem {z} (hz : z ∈ L) : j z ∈ X.aFrobRoots v := by
    rw [← e]; exact Multiset.mem_map_of_mem _ hz
  let l := L.map fun z ↦ (b v.p)⁻¹ * z
  have eq : raw (b v.p) l = L := by
    simp [raw, l, Multiset.map_map, bn]
  have member (z) (hz : z ∈ l) : j (b v.p * z) ∈ X.aFrobRoots v := by
    apply mem
    rw [← eq]
    exact Multiset.mem_map.mpr ⟨z, hz, rfl⟩
  refine ⟨l, ⟨?_, ?_, fun σ z hz ↦ ?_, fun z hz ↦ ?_⟩, by rw [eq, e]⟩
  · simpa [aFrobRoots, l] using congrArg Multiset.card e
  · rw [eq]
    intro g hg
    have eq (z) (hz : z ∈ F) : (j.comp g) z = j z := by
      obtain ⟨x, rfl⟩ := LField.mem_subfield.mp (show z ∈ E.subfield from hE hz)
      simp [hg]
    obtain ⟨L', e', e''⟩ := roots _ eq
    have : L' = L := Multiset.map_injective j.injective (e'.trans e.symm)
    subst L'
    apply Multiset.map_injective j.injective
    rw [Multiset.map_map, e]
    exact e''
  · have wj := gp.weight v hv _ (member z hz)
    have e' : ‖σ (b v.p)‖ = swell w v.p := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (swell_pos _ _).le,
        swell_sq, ← norm_pow, ← map_pow, hsq]
      simp
    have norm := (((hasAllNorm_map_iff j).mp wj).map σ).norm
    rw [map_mul, norm_mul, e', hw, v.q_rat,
      Real.rpow_def_of_pos (by exact_mod_cast v.p.prop.pos), mul_comm (Real.log _)] at norm
    apply mul_left_cancel₀ (swell_pos w v.p).ne'
    rw [norm, mul_one, swell]
    simp
  · apply (isIntegral_algHom_iff j.toIntAlgHom j.injective).mp
    exact gp.integral he v hv _ (member z hz)

variable [LocalWDTheory] [GeoAPI] [GoodPrimeTheorem] [ClearPNT]

-- Effective case. Construct a simultaneous model; measured primes U and
-- arithmetic data for signal (including PNT via `signal`), coefficients,
-- levels (registry) and readings.
lemma germinate_eff {w : ℕ} (h : Clear ι w X) (hs : X.Simple) (he : X.Effective)
    (D : Set (FinPlace ℚ)) (d : D.Finite) :
    ∃ m : Model ℓ, m.Valid ∧ Feeds ι w X D m.s := by
  classical
  let U := {p | place p ∉ D ∧ X.Good (place p)}
  have hu : U ∈ cofinite := by
    have t := (show ∀ᶠ v in cofinite, v ∉ D from mem_cofinite.mpr (show Dᶜᶜ.Finite by simpa)).and
      h.geo.eventually_good
    simpa [U, place, Filter.eventually_iff] using
      FinPlace.ratEquiv.symm.injective.tendsto_cofinite.eventually t
  let j : A →+* QpBar ℓ := (IsAlgClosed.lift (R := ℚ)).toRingHom
  let σ := ι.toRingHom.comp j
  choose b hb sq using choose_boost σ w
  have hw : X.arithWeight = w := by simpa using h.arithWeight_eq hs
  obtain ⟨E, hi, notes, bad, v, τ, R, agree, i⟩ := ((with_i σ).and
    ((all_notes h.geo hs he w hw j b sq).and
     ((fallback w X.dim b sq U hu).and (descend h.geo.isContinuous X.dim rfl j)))).exists
  have bg := i.geometric_iff.mpr h.geo
  obtain ⟨k, M, expands, mg, me, mur⟩ := expand τ R bg (i.effective_iff.mpr he)
  have sel (p) : ∃ L, Notes X.dim E (b p) L ∧
      (p ∈ U → (raw (b p) L).map j = X.aFrobRoots (place p)) := by
    by_cases hp : p ∈ U
    · simpa [hp] using notes _ hp.2
    · exact ⟨_, bad p hp, fun h ↦ (hp h).elim⟩
  choose L notesL eq using sel
  choose u unit sums using fun p ↦ enumerate σ _ ((notesL p).unit σ) (notesL p).card
  have hu' (v' : FinPlace ℚ) : v'.p ∈ U ↔ v' ∉ D ∧ X.Good v' := by
    simp [U, show place v'.p = v' from FinPlace.ratEquiv.symm_apply_apply _]
  have rel : ∀ v' : FinPlace ℚ, v'.p ∈ U → ∀ t : ℤ,
      ∑ a, u v'.p a ^ t = note ι w X v' t := by
    intro v' hv t
    have e := eq _ hv
    rw [show place v'.p = v' from FinPlace.ratEquiv.symm_apply_apply _] at e
    have bh : σ (b v'.p) = timbre w v' := by
      rw [hb, swell, timbre_exp, v'.q_rat]; push_cast; rfl
    have tones_eq : tones ι w X v' = (L v'.p).map σ := by
      rw [tones, ← e, raw, Multiset.map_map, Multiset.map_map]
      congr 1
      funext z
      change pitchWeight w v' * σ (b v'.p * z) = σ z
      rw [map_mul, bh, pitchWeight, inv_mul_cancel_left₀ (by exact_mod_cast (timbre_pos w v').ne')]
    rw [note_tones, tones_eq, Multiset.map_map]
    simpa using sums v'.p t
  obtain ⟨s, good, rho, valid, spectrum, feeds, pnt⟩ := signal h hs hu hu' u unit rel
  have away {p} (hp : p ∈ U) : p.val ≠ ℓ := by simpa [place] using hp.2.1
  have roots {p} (hp : p ∈ U) : (big τ.val R).roots (fr p) =
      (L p).map (fun z ↦ j (b p * z)) := by
    rw [i.roots]
    change X.aFrobRoots (place p) = _
    rw [← eq p hp, raw, Multiset.map_map]
    rfl
  have simple : (big τ.val R).Simple := i.simple.mpr hs
  have good' {p} (hp : p ∈ s.good) : p ∈ U := good ▸ hp
  have big_good {p} (hp : p ∈ s.good) : (big τ.val R).Good (place p) :=
    i.good_iff.mpr (good' hp).2
  exact ⟨{ n := X.dim, pos := hs.dim_pos, w, E, σ, i := hi, j, v, τ, agree, R, k
           rep := M, cont := mg.isContinuous, expands, L, b, swell_eq := hb
           notes := notesL, s, valid, spectrum, pnt
           rho := fun p h ↦ (rho p h).trans (sums p h)
           cofin := good.symm ▸ hu
           away := fun hp ↦ away (good' hp)
           unram := fun hp ↦ mur _ (big_good hp).2
           roots := fun hp ↦ roots (good' hp)
           ss := fun hp ↦ fss bg simple _ (big_good hp) }, ⟨mg, me⟩, feeds⟩

/-- For simple geometric X, use a Tate twist to make the effective model.

The signal then feeds X itself (good places and tones are preserved). -/
public theorem germinate {a : ℤ} (h : Clear ι a X) (hs : X.Simple)
    (D : Set (FinPlace ℚ)) (d : D.Finite) :
    ∃ m : Model ℓ, m.Valid ∧ Feeds ι a X D m.s := by
  obtain ⟨t, he⟩ := h.geo.exists_effective_tate
  have hc := h.tate hs t
  have ht : (X.tate t).Simple := hs.twist _
  obtain ⟨w, hw⟩ := (GoodPrimeTheorem.simple hc.geo ht).weight_nat he
  rw [hc.arithWeight_eq ht] at hw
  have e : a + 2 * t = (w : ℤ) := by exact_mod_cast hw
  obtain ⟨m, hm, f⟩ := germinate_eff (e ▸ hc) ht he D d
  rw [← e] at f
  refine ⟨m, hm, ⟨fun v => ?_, fun v hv => ?_⟩⟩
  · rw [f.good, good_tate_iff]
  · simpa only [note_tate t v (((f.good v).mp hv).2.1), dim_tate] using f.powers v hv

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source
