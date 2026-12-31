module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Bill
public import OAI.NumberTheory.Langlands.LFieldEnvelope
public import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.API
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Settings
import OAI.NumberTheory.Langlands.FinPlace.Absolute
import OAI.NumberTheory.Langlands.FinPlace.RelativeOf
import OAI.NumberTheory.Langlands.WeightSum
import OAI.NumberTheory.Langlands.FinPlace.Indices
import OAI.NumberTheory.Langlands.TraceSample
import OAI.NumberTheory.Langlands.LFieldFrobenius
import OAI.NumberTheory.Langlands.FrobeniusLabel

/-!
# Galois labels for verticals

Number field F, closure placement ι. Labels at a Galois field K containing F are
the restriction image, of index [F:ℚ]. This gives decks with any coarse subfield
still containing F as base.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

variable {F : Type} [Field F] [NumberField F]
    (ι : ClosureHom ℚ F) {K L : GField}

def label (K : GField) : AbsGal F →* K.G :=
  K.proj.comp ι.galMap.toMonoidHom

omit [NumberField F] in
@[simp] theorem res_label (h : K ≤ L) (g) :
    GField.res h (label ι L g) = label ι K g :=
  GField.res_proj ..

abbrev Over (K : GField) : Prop := LField.of ι ≤ K.toLField

variable {ι}

theorem card_range_label (h : Over ι K) :
    Module.finrank ℚ F * Nat.card (label ι K).range = Nat.card K.G := by
  have hi : (label ι K).range.index = Module.finrank ℚ F := by
    rw [label, MonoidHom.range_comp, Subgroup.index_map_eq _ K.surjective_proj]
    · rw [← ι.d_of, ← LField.index_U, LField.U_of]
      rfl
    rw [K.ker_proj]
    exact LField.U_le_range h
  rw [← hi, Subgroup.index_mul_card]

theorem Over.trans (h : Over ι K) (e : K ≤ L) : Over ι L := le_trans h e

theorem liftable (h : Over ι K) (e : K ≤ L) (i : (GField.res e).ker) :
    ∃ g, label ι L g = i.val :=
  LField.exists_of_res_eq h e (σ := 1) (by rw [map_one, map_one]; exact i.property)


def galDeck (h : Over ι K) (e : K ≤ L) : Deck (AbsGal F) L.G K.G where
  lab := label ι L
  base := GField.res e
  onto := GField.surjective_res e
  t i := (liftable h e i).choose
  lab_t i := (liftable h e i).choose_spec

@[simp] theorem key_eq (h : Over ι K) (e : K ≤ L) :
    (galDeck h e).key = label ι K := funext (res_label ι e)

theorem label_tag_one (h : Over ι K) (e : K ≤ L) (i) :
    label ι K ((galDeck h e).t i) = 1 := by
  rw [← key_eq h e, Deck.key, Deck.lab_t]
  exact i.property

theorem card_keys (h : Over ι K) (e : K ≤ L) :
    Module.finrank ℚ F * Nat.card (Set.range (galDeck h e).key) = Nat.card K.G := by
  rw [key_eq]
  exact card_range_label h

open FinPlace

def down (h : Over ι K) (v : FinPlace K) : FinPlace F :=
  v.restrict (LField.map h).base

@[simp] theorem p_down (h : Over ι K) (v) : (down h v).p = v.p := p_restrict ..

abbrev Clear (K : GField) (p : Nat.Primes) : Prop :=
  (ratEquiv.symm p).Unram K

theorem inertia_bot (w : FinPlace K) (hu : Clear K w.p) :
    w.inertia ℚ = ⊥ :=
  (unram_iff_inertia w.restrict_rat).mp hu

theorem res_ar (e : K ≤ L) (w : FinPlace L) (hu : Clear K w.p) :
    GField.res e (w.arFrob ℚ) = (w.below e).arFrob ℚ := by
  have h := (w.isFrobPow_arFrob 1).res e
  rw [isFrobPow_iff, inertia_bot (w.below e) (by rwa [p_below]), Subgroup.mem_bot] at h
  simpa [mul_inv_eq_one] using h

theorem entry (h : Over ι K) (w : FinPlace K) (hu : Clear K w.p)
    {g} (hg : label ι K g = w.arFrob ℚ) :
    (down h w).q = w.p.val ∧
    ∃ ψ, IsConj (down h w).aFrob ψ ∧ label ι K ψ = w.arFrob ℚ := by
  obtain ⟨hq, σ, he⟩ := w.frobenius_label h ((unram_iff w.restrict_rat).mp hu)
    ⟨g, hg⟩ (down h w) rfl
  exact ⟨hq, _, isConj_iff.mpr ⟨σ, rfl⟩, he⟩

theorem down_below (h : Over ι K) (e : K ≤ L) (w : FinPlace L) :
    down h (w.below e) = down (h.trans e) w := by
  have he := LField.map_le h (show K.toLField ≤ L.toLField from e)
  unfold down
  rw [he]
  rfl

theorem labels_iff (h : Over ι K) (v : FinPlace F) (hu : Clear K v.p) (l : K.G) :
    (∃ w : FinPlace K, down h w = v ∧ w.arFrob ℚ ^ v.resDeg = l) ↔
    (∃ ψ, IsConj v.aFrob ψ ∧ label ι K ψ = l) := by
  refine (v.frobenius_label_iff h hu l).trans ⟨?_, ?_⟩
  · rintro ⟨σ, he⟩
    exact ⟨_, isConj_iff.mpr ⟨σ, rfl⟩, he⟩
  · rintro ⟨_, hc, he⟩
    obtain ⟨σ, rfl⟩ := isConj_iff.mp hc
    exact ⟨σ, he⟩

theorem ar_order (w : FinPlace K) (hu : Clear K w.p) :
    orderOf (w.arFrob ℚ) = w.resDeg := by
  have h (n : ℕ) : orderOf (w.arFrob ℚ) ∣ n ↔ w.resDeg ∣ n := by
    have h := w.arFrob_zpow_mem ℚ n
    rw [inertia_bot w hu, Subgroup.mem_bot, inertiaDeg_rat] at h
    rw [orderOf_dvd_iff_pow_eq_one]
    exact_mod_cast h
  exact Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl)

/-- Frobenius tickets concentrated on a fiber above one place of the intermediate field K. -/
theorem cluster (h : Over ι K) (e : K ≤ L) (v : FinPlace F)
    (hk : Clear K v.p) (hl : Clear L v.p) {ψ} (hc : IsConj v.aFrob ψ) :
    ∃ u : FinPlace K, u.p = v.p ∧ ∀ w : FinPlace L, w.below e = u →
      ∃ σ, IsConj ψ σ ∧ label ι K σ = label ι K ψ ∧
        label ι L σ = w.arFrob ℚ ^ v.resDeg := by
  obtain ⟨u, hu, he⟩ := (labels_iff h v hk _).mpr ⟨ψ, hc, rfl⟩
  refine ⟨u, by rw [← hu, p_down], fun w hw => ?_⟩
  have hv : down (h.trans e) w = v := by rw [← down_below h e, hw, hu]
  obtain ⟨σ, hc', he'⟩ := (labels_iff (h.trans e) v hl _).mp ⟨w, hv, rfl⟩
  refine ⟨σ, hc.symm.trans hc', ?_, he'⟩
  rw [← res_label ι e, he', map_pow, res_ar e w (by rwa [← p_down (h.trans e), hv]),
    hw, he]

open Real (log)

def wheel (K : GField) (p : Nat.Primes) : ℝ :=
  log (p_surjective (K := K) p).choose.q

theorem resDeg_eq {u v : FinPlace K} (h : u.p = v.p) : u.resDeg = v.resDeg := by
  have he : u.restrict (algebraMap ℚ K) = v.restrict (algebraMap ℚ K) := by
    rw [restrict_rat, restrict_rat, h]
  obtain ⟨σ, rfl⟩ := exists_smul_eq he
  simp [← inertiaDeg_rat]

theorem log_q (v : FinPlace F) : log v.q = v.resDeg * log v.p.val := by
  rw [q_eq, Nat.cast_pow, Real.log_pow]

theorem half_log (p : Nat.Primes) : 1/2 ≤ log p.val := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at h
  exact (by linarith : 1/2 ≤ log 2).trans
    (Real.log_le_log (by norm_num) (by exact_mod_cast p.property.two_le))

theorem log_pos (p : Nat.Primes) : 0 < log p.val :=
  (by norm_num : (0:ℝ)<1/2).trans_le (half_log p)

theorem log_le_q (v : FinPlace F) : log v.p.val ≤ log v.q := by
  rw [log_q]
  exact le_mul_of_one_le_left (log_pos _).le (by exact_mod_cast v.resDeg_pos)

theorem wheel_eq (w : FinPlace K) : wheel K w.p = log w.q := by
  have h := (p_surjective (K := K) w.p).choose_spec
  rw [wheel, log_q, log_q, resDeg_eq h, h]

theorem wheel_lower (K : GField) (p : Nat.Primes) : 1/2 ≤ wheel K p := by
  obtain ⟨w, rfl⟩ := p_surjective (K := K) p
  rw [wheel_eq]
  exact (half_log _).trans (log_le_q w)

theorem wheel_ar (e : K ≤ L) (w : FinPlace L) (hu : Clear K w.p) :
    wheel K w.p = orderOf (GField.res e (w.arFrob ℚ)) * log w.p.val := by
  rw [res_ar e w hu, ← p_below w e, wheel_eq, ar_order _ (by rwa [p_below]), log_q]

theorem wheel_multiple (h : Over ι K) (v : FinPlace F) (hu : Clear K v.p) :
    ∃ j : ℕ, wheel K v.p = j * log v.q := by
  obtain ⟨w, rfl, _⟩ := (labels_iff h v hu _).mpr ⟨_, IsConj.refl _, rfl⟩
  have he := resDeg_mul_inertiaDegOf (show w.restrict _ = down h w from rfl)
  exact ⟨w.inertiaDegOf (LField.map h).base, by
    rw [p_down, wheel_eq, log_q, ← he, log_q, p_down, Nat.cast_mul]
    ring⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

/-!
## Galois bills and tickets

Measure at the label field itself. Failures of sampling can be billed to
degree-one omissions in the ground field. A test prime can buy tickets
measuring either a single place of the label field, or a fiber above one
place of an intermediate field.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

open FinPlace _root_.Finset Restr Incidence
open Real (exp log)

section Weight

variable {F : Type} [Field F] [NumberField F] {L : GField}

theorem weight_mul (v : FinPlace F) :
    (Module.finrank ℚ F : ℝ) * v.toPlace.weight = v.absRamIdx * (v.resDeg : ℝ) := by
  rw [Place.weight, mul_div_cancel₀]
  · exact_mod_cast v.absDegree_comp
  · exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'

theorem weight_lower (v : FinPlace L) : (L.d : ℝ)⁻¹ ≤ v.toPlace.weight := by
  rw [inv_le_iff_one_le_mul₀ (by exact_mod_cast Module.finrank_pos), mul_comm, weight_mul]
  exact_mod_cast Nat.mul_pos v.absRamIdx_pos v.resDeg_pos

theorem weight_one (f : F →+* L) {v : FinPlace F} (hq : v.q = v.p.val)
    {w : FinPlace L} (hw : w.restrict f = v) (hu : Clear L w.p) :
    (Module.finrank ℚ F : ℝ) * v.toPlace.weight = 1 := by
  have hr := absRamIdx_mul_ramIdxOf hw
  rw [← ramIdx_rat w, (unram_iff w.restrict_rat).mp hu] at hr
  have hd : v.resDeg = 1 :=
    (pow_right_strictMono₀ v.p.property.one_lt).injective (by rw [← q_eq, pow_one, hq])
  rw [weight_mul, (Nat.eq_one_of_mul_eq_one_right hr), hd]
  norm_num

open scoped Classical in
theorem sum_fiber (r : Request L L) (f : F →+* L) {v : FinPlace F} (hv : v.p ∈ r.primes) :
    ∑ i : r.V with i.val.restrict f = v, i.val.toPlace.weight = v.toPlace.weight := by
  rw [← v.sum_weight_over f]
  apply sum_bij (fun i _ => i.val)
  · intro i hi
    simpa using (mem_filter.mp hi).2
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro w hw
    have he : w.restrict f = v := by simpa using hw
    have hm : w ∈ r.places := by rwa [r.mem_places, ← p_restrict w f, he]
    exact ⟨⟨w, hm⟩, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
  · intros; rfl

end Weight

variable {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {K L : GField}
    {congr : ℕ → AbsGal F → AbsGal F → Prop} {T : Set (FinPlace F)}

/-- Activation and size conditions at the label field. -/
structure Gate (r : Request L L) (bad : Finset Nat.Primes) (s : Scale) : Prop where
  clear p : p ∉ bad → Clear L p
  size : (L.d : ℝ) ≤ exp s.R
  anchor : r.anchor ∈ bad
  spare : r.anchor ∈ r.primes

namespace Gate

variable {r : Request L L} {bad : Finset Nat.Primes} {s : Scale}
  (H : Gate r bad s) (h : Over ι K) (e : K ≤ L)

local notation "P" => route r bad s id

theorem frob (i : r.V) : (P).frob i = Equiv.mulLeft (i.val.arFrob ℚ) := by
  have he : r.place i = i.val := by
    rw [Request.place, show GField.incl r.le = RingHom.id L from LField.incl_refl _, restrict_id]
  simp only [route, he, id_eq]

include H

theorem billable {n} (hf : ∀ g g', label ι L g = label ι L g' → congr n g g') :
    Billable (galBoard congr T) n P (galDeck h e) := by
  classical
  intro S y t
  let M := missingWindow S y t
  let d (i : r.V) := down (h.trans e) i.val
  let I := univ.filter fun i => i ∈ (P).active ∧ d i ∈ M
  have ha i (hi : i ∈ I) : i ∈ (P).active ∧ d i ∈ M := (mem_filter.mp hi).2
  refine ⟨I, fun i hi => (ha i hi).1, missingMass_nonneg .., ?_, ?_⟩
  · change _ ≤ _ * missingMass S y t
    have hc : (Nat.card K.G : ℝ) =
        (Module.finrank ℚ F : ℝ) * Nat.card (galDeck h e).Keys := by
      exact_mod_cast (card_keys h e).symm
    rw [hc, mul_comm (Module.finrank ℚ F : ℝ), mul_assoc]
    gcongr
    rw [missingMass_eq_sum, ← sum_fiberwise_of_maps_to (fun i hi => (ha i hi).2),
      mul_sum]
    apply sum_le_sum
    intro v hv
    have hq := (mem_missingWindow.mp hv).2.1
    have hn : 0 ≤ log v.q / v.q := div_nonneg
      ((log_pos _).le.trans (log_le_q v)) (Nat.cast_nonneg _)
    let S' := I.filter fun i => d i = v
    rcases S'.eq_empty_or_nonempty with h0 | ⟨i, hi⟩
    · dsimp [S'] at h0; rw [h0, sum_empty, mul_zero]
      exact hn
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    let f := (LField.map (h.trans e)).base
    have hw := weight_one f hq (w := i.val) he (H.clear _ (ha i hi).1.1)
    have hp (j) (hj : d j = v) : v.p = j.val.p := by rw [← hj, p_down]
    have hw' : ∑ j ∈ S', (P).n j ≤ v.toPlace.weight := by
      have hm : v.p ∈ r.primes := by rw [hp i he, ← r.mem_places]; exact i.property
      rw [← sum_fiber r f hm]
      exact sum_le_sum_of_subset_of_nonneg
        (fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)
        (fun j _ _ => j.val.toPlace.weight_pos.le)
    calc
      _ = log v.q / v.q * (Module.finrank ℚ F * ∑ j ∈ S', (P).n j) := by
        rw [mul_left_comm, mul_sum (a := log v.q / v.q)]
        congr 1
        apply sum_congr rfl
        intro j hj
        rw [hq, hp j (mem_filter.mp hj).2, Real.exp_neg]
        change log _ * (exp (log _))⁻¹ * _ = _
        rw [Real.exp_log (by exact_mod_cast j.val.p.property.pos), div_eq_mul_inv]
      _ ≤ _ := mul_le_of_le_one_right hn
        ((mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg _)).trans hw.le)
  · intro i g g' hi hy he hn
    rw [frob] at he
    change i.val.arFrob ℚ * label ι L g = label ι L g' at he
    have he' : label ι L (g' * g⁻¹) = i.val.arFrob ℚ := by
      rw [map_mul, ← he, map_inv, mul_inv_cancel_right]
    obtain ⟨hq, ψ, hc, heψ⟩ := entry (h.trans e) i.val (H.clear _ hi.1) he'
    have hp : (d i).q = (d i).p.val := hq.trans (by rw [p_down])
    refine ⟨d i, ?_, hp, congrArg (fun q : ℕ => log q) hq,
      ψ, hc, hf _ _ (he'.trans heψ.symm)⟩
    by_contra hv
    apply hn
    refine mem_filter.mpr ⟨mem_univ _, hi, mem_missingWindow.mpr ⟨?_, hp, hv⟩⟩
    rw [hq]
    exact Set.mem_Icc.mpr (by
      change |log i.val.p.val - y| ≤ t at hy
      constructor <;> linarith only [abs_le.mp hy])

structure Test (r : Request L L) (bad : Finset Nat.Primes) (s : Scale) (K : GField)
    (v : FinPlace F) : Prop where
  clear : Clear K v.p
  good : v.p ∉ bad
  track : v.p ∈ r.primes
  range : log v.p.val ≤ 2 * s.R

variable {v : FinPlace F} (ht : Test r bad s K v)

include ht

theorem admits (I : Finset r.V) (σ : r.V → AbsGal F) (hne : I.Nonempty)
    (hi : ∀ i ∈ I, i.val.p = v.p ∧ label ι L (σ i) = i.val.arFrob ℚ ^ v.resDeg) :
    ∃ t : Ticket P (galDeck h e) (wheel K v.p) (log v.q), t.S = I ∧ t.σ = σ := by
  obtain ⟨a, ha⟩ := p_surjective (K := L) r.anchor
  have hm : a ∈ r.places := by rw [r.mem_places, ha]; exact H.spare
  refine ⟨⟨I, ⟨a, hm⟩, ?_, σ, ?_, ?_⟩, rfl, rfl⟩
  · intro hw
    exact ht.good ((ha.symm.trans (hi _ hw).1) ▸ H.anchor)
  · obtain ⟨i, hi⟩ := hne
    refine le_trans ?_ (single_le_sum (fun j _ => j.val.toPlace.weight_pos.le) hi)
    rw [Real.exp_neg, ← one_div]
    exact (one_div_le_one_div_of_le (by exact_mod_cast Module.finrank_pos) H.size
      |>.trans (by rw [one_div]; exact weight_lower i.val))
  · intro i imi
    obtain ⟨hp, he⟩ := hi i imi
    have hu : Clear K i.val.p := hp.symm ▸ ht.clear
    refine ⟨⟨?_, ?_⟩, half_log _, i.val.arFrob ℚ, frob i,
      (hp ▸ wheel_ar e _ hu), v.resDeg, v.resDeg_pos, ?_, he⟩
    · exact hp.symm ▸ ht.good
    · change log i.val.p.val ≤ 2 * s.R
      rw [hp]; exact ht.range
    · change log v.q = v.resDeg * log i.val.p.val
      rw [hp, log_q]

theorem single (ψ : AbsGal F) (hc : IsConj v.aFrob ψ) :
    ∃ t : Ticket P (galDeck h e) (wheel K v.p) (log v.q), ∀ i, t.σ i = ψ := by
  classical
  obtain ⟨w, hd, he⟩ := (labels_iff (h.trans e) v (H.clear _ ht.good) _).mpr ⟨ψ, hc, rfl⟩
  have hp : w.p = v.p := by rw [← hd, p_down]
  have hm : w ∈ r.places := by rw [r.mem_places, hp]; exact ht.track
  obtain ⟨t, _, he⟩ := H.admits h e ht {⟨w,hm⟩} (fun _ => ψ) (singleton_nonempty _) (by
    intro i hi
    rw [mem_singleton] at hi
    subst i
    exact ⟨hp, he.symm⟩)
  exact ⟨t, by rw [he]; intro; rfl⟩

theorem multi {M : GField} (e₁ : K ≤ M) (e₂ : M ≤ L)
    (hu : Clear M v.p) (hs : s.d ≤ (M.d : ℝ)⁻¹)
    (ψ : AbsGal F) (hc : IsConj v.aFrob ψ) :
    ∃ t : Ticket P (galDeck h e) (wheel K v.p) (log v.q),
      (∀ i, IsConj ψ (t.σ i)) ∧ (∀ i, label ι M (t.σ i) = label ι M ψ) ∧
      s.d ≤ ∑ i ∈ t.S, (P).n i := by
  classical
  obtain ⟨u, hp, hn⟩ := cluster (h.trans e₁) e₂ v hu (H.clear _ ht.good) hc
  let I := univ.filter fun i : r.V => i.val.below e₂ = u
  have hm : (∑ i ∈ I, (P).n i) = u.toPlace.weight :=
    sum_fiber r (GField.incl e₂) (by rw [hp]; exact ht.track)
  have hne : I.Nonempty := nonempty_iff_ne_empty.mpr fun h0 => by
    rw [h0, sum_empty] at hm
    exact u.toPlace.weight_pos.ne hm
  have aux (i : r.V) : ∃ σ, IsConj ψ σ ∧ label ι M σ = label ι M ψ ∧
      (i ∈ I → i.val.p = v.p ∧ label ι L σ = i.val.arFrob ℚ ^ v.resDeg) := by
    by_cases hi : i ∈ I
    · obtain ⟨_, hd⟩ := mem_filter.mp hi
      obtain ⟨σ, ha, hb, hc⟩ := hn _ hd
      exact ⟨σ, ha, hb, fun _ => ⟨by rw [← hp, ← hd, p_below], hc⟩⟩
    · exact ⟨ψ, IsConj.refl _, rfl, fun h => (hi h).elim⟩
  choose σ hσ hσ' he using aux
  obtain ⟨t, ht₁, ht₂⟩ := H.admits h e ht I σ hne he
  refine ⟨t, ?_⟩
  rw [ht₁, ht₂, hm]
  exact ⟨hσ, hσ', hs.trans (weight_lower u)⟩

end Gate
end OAI.NumberTheory.Langlands.WeightMonodromy.Vertical
