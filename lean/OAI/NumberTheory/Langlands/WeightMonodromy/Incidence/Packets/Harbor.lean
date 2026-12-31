module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets
public import OAI.NumberTheory.Langlands.PNT.PNTSharpChebotarev
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Result
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Climate
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets.Venue
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Settings
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request.PrimeDot
import OAI.NumberTheory.Langlands.FrobeniusLabel

/-!
# Venue and compatible panel at large radius

For packet constructions.

Complete over sharp Chebotarev and the restriction theorem.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets

open Restr Real _root_.Filter

variable {K K₀ : GField} {r : Request K K} {bad : Set (FinPlace ℚ)}
variable {exc : Finset Nat.Primes} {p : Scale} {T R : ℝ}

private lemma mass_one (r : Request K K) (q : Nat.Primes)
    (hq : q ∉ exc) (hp : q ∈ r.primes) (hle : log q.val ≤ 2 * p.R) :
    ∑ v ∈ (route r exc p id).places (log q.val), r.world.n v = 1 := by
  classical
  have he : (route r exc p id).places (log q.val) = Finset.univ.filter
      (fun v : r.V => v.val.p = q) := by
    ext v
    simp only [Route.places, Finset.mem_filter, Finset.mem_univ, true_and]
    change (v.val.p ∉ exc ∧ log v.val.p.val ≤ _) ∧ log v.val.p.val = _ ↔ _
    constructor
    · rintro ⟨_, h⟩
      have := congrArg exp h
      have pos (p : Nat.Primes) : (0 : ℝ) < p.val := PNT.primes.pos p
      rw [exp_log (pos _), exp_log (pos _)] at this
      exact Subtype.ext (by exact_mod_cast this)
    · rintro rfl
      exact ⟨⟨hq, hle⟩, rfl⟩
  rw [he]
  have h := r.dot_primes (fun p => if p = q then 1 else 0)
  simpa [World.dot, mul_ite, ← Finset.sum_filter, hp] using h

private lemma label (q : FinPlace ℚ) (hu : q.Unram K)
    (w : FinPlace K) (hw : w.p = q.p) :
    ∃ σ : AbsGal ℚ, K.proj (σ * q.aFrob * σ⁻¹) = w.arFrob ℚ := by
  have h : LField.of (ClosureHom.id ℚ) ≤ K.toLField := by
    apply le_trans _ (LField.of_base _).le
    rw [LField.of_le_of]
    exact fun τ _ => ⟨τ, ClosureHom.id_galMap_apply _⟩
  have hx : (FinPlace.ratEquiv.symm q.p).Unram K := by
    rwa [show FinPlace.ratEquiv.symm q.p = q from FinPlace.ratEquiv.symm_apply_apply q]
  obtain ⟨σ, he⟩ := (FinPlace.frobenius_label_iff (K := K) h q hx (w.arFrob ℚ)).mp
    ⟨w, FinPlace.p_injective (by rw [FinPlace.p_restrict, hw]), by simp⟩
  rw [ClosureHom.id_galMap_apply] at he
  exact ⟨σ, he⟩

private lemma screen {c b} (hr : Ready c b r exc p)
    (hb : ∀ q ∈ bad, q.p ∈ exc) (hm : ∀ q ∈ exc, log q.val < T / 2)
    (hs : T ^ 2 ≤ p.R) (ht : 2 * T ≤ p.R) :
    (route r exc p id).Screen bad T where
  precision := exp_le_exp.mpr (show -4 * p.R ≤ _ by linarith only [hs, sq_nonneg T])
  prime v hv := by
    let q := FinPlace.ratEquiv.symm v.val.p
    have he : q.p = v.val.p := FinPlace.p_ratEquiv_symm _
    refine ⟨q, ?_, fun h => hv.1 (he ▸ hb _ h), ?_⟩
    · rw [q.q_rat, he]; rfl
    have hp : q.Unram K := hr.unram _ hv.1
    have hw : (r.place v).p = q.p := by rw [he, Request.place, FinPlace.p_restrict]
    obtain ⟨σ, hs⟩ := label q hp (r.place v) hw
    exact ⟨σ, fun x => by rw [hs]; rfl⟩
  total q hq := by
    rw [q.q_rat] at *
    have h' : log q.p.val ≤ p.R := hq.2.trans ht
    have hh : p.R ≤ horizon K p.R :=
      le_trans (((le_max_left p.R 1).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg K.d))).trans
        (le_add_of_nonneg_right (abs_nonneg _))) (le_self_pow₀ (by
          linarith only [le_max_right p.R 1, Nat.cast_nonneg (α := ℝ) K.d,
            abs_nonneg (log (NumberField.rootDiscr K))]) (by decide))
    exact mass_one r q.p (fun h => (hm _ h).not_ge hq.1)
      (hr.primes (mem_need.mpr (h'.trans hh)))
      (by linarith only [h', hs, sq_nonneg T])

@[expose] public section

/-- A warmed venue and a panel compatible with it. -/
structure Harbor (K : GField) (bad : Set (FinPlace ℚ)) (T R : ℝ)
    (Ω : Type) (rate : ℝ) where
  r : Request K K
  budget : ℝ
  result : Result Ω r budget rate
  venue : Venue K r.V r.A result.C
  armed : Armed venue (RegularSet K R) bad T R

variable {Ω : Type} {rate : ℝ}

def Harbor.normal (h : Harbor K bad T R Ω rate)
    {X : h.result.C} (hx : len h.result.C X = 1) : Panel.Normal Ω rate where
  C := h.result.C
  D := h.result.D
  panel := h.result.panel
  X := X
  len_X := hx
  rate_eq := h.result.rate_eq

end

private lemma anchor (bad : Set (FinPlace ℚ)) (hb : bad.Finite) :
    ∃ p : Nat.Primes, 29 ≤ p.val ∧ FinPlace.ratEquiv.symm p ∉ bad := by
  obtain ⟨n, hn⟩ := (hb.image (fun q => q.p.val)).bddAbove
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (n + 29)
  let q : Nat.Primes := ⟨p, hp'⟩
  refine ⟨q, (by omega : 29 ≤ p), fun h => ?_⟩
  have : (FinPlace.ratEquiv.symm q).p.val ≤ n := hn ⟨_, h, rfl⟩
  rw [FinPlace.p_ratEquiv_symm] at this
  change p ≤ n at this
  omega

@[expose] public def poolVenue {Ω : Type} {rate b : ℝ} (r : Request K K)
    (A : Result Ω r b rate) (exc : Finset Nat.Primes) (R : ℝ) :
    Venue K r.V r.A A.C :=
  ⟨A.diagram, r.world, {v | v.val.p ∉ exc ∧ r.world.L v ≤ 2 * R}⟩

/-- Supplied with arithmetic parameters; optionally request data for a
second, larger envelope as well. -/
public theorem get_pool [PNT.SharpChebotarev] (hr : RestrictionThm)
    (hb : bad.Finite) :
    ∀ᶠ T in atTop, ∀ R, T ^ 2 ≤ R → ∀ K : GField,
      (∀ p : FinPlace ℚ, p ∉ bad → p.Unram K) → log (NumberField.rootDiscr K) ≤ R →
      ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (rate : ℝ), 0 < rate →
        ∀ Z ≥ R, ∃ (r : Request K K) (b : ℝ) (A : Result Ω r b rate) (exc : Finset Nat.Primes),
          (∀ p : Scale, p.R = R ∨ p.R = Z → p.Valid → Ready PNT.chebC b r exc p) ∧
          Armed (poolVenue r A exc R) (RegularSet K R) bad T R := by
  obtain ⟨b, _, rr⟩ := hr
  obtain ⟨q, hq, hgood⟩ := anchor bad hb
  let exc := insert q (hb.toFinset.image FinPlace.p)
  have hbad (p) (hp : p ∈ bad) : p.p ∈ exc :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hb.mem_toFinset.mpr hp))
  obtain ⟨c, hc⟩ := (exc.finite_toSet.image (fun p => log p.val)).bddAbove
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop PNT.chebC,
    eventually_ge_atTop (log q.val), eventually_ge_atTop (exc.card : ℝ),
    eventually_ge_atTop 2, eventually_gt_atTop (2*c)]
  intro T hbudget hcheb hlog hcard ht ht' R hs K hk hrd Ω _ _ rate hrate Z hz
  let r : Request K K := ⟨le_rfl, need K R ∪ need K Z, {q}, q⟩
  have hv : r.Valid := ⟨hq, hk _ hgood⟩
  obtain ⟨A⟩ := rr r hv Ω rate hrate
  have ready (p : Scale) (e : p.R = R ∨ p.R = Z) (hp : p.Valid) :
      Ready PNT.chebC b r exc p := by
    have unram (x) (hx : x ∉ exc) : (FinPlace.ratEquiv.symm x).Unram K :=
      hk _ (fun h => hx (by simpa using hbad _ h))
    have le : R ≤ p.R := e.elim Eq.ge (fun he => hz.trans he.ge)
    have htR : T ≤ p.R := (by nlinarith only [ht] : T ≤ T^2).trans (hs.trans le)
    refine ⟨hv, hp, hcheb.trans htR, hbudget.trans htR, hlog.trans htR, ?_,
      unram, Finset.mem_insert_self .., hcard.trans htR⟩
    rcases e with e | e
    · rw [e]
      exact Finset.subset_union_left
    · rw [e]
      exact Finset.subset_union_right
  refine ⟨r, b, A, exc, ready, ?_, ?_⟩
  · exact ⟨none, some ⟨q, Finset.mem_singleton_self _⟩, by simp⟩
  · intro p he hp
    have hs := hs.trans he.ge
    have g := ready p (.inl he) hp
    have rd := hrd.trans he.ge
    have hroute : (poolVenue r A exc R).route p = route r exc p id := by
      unfold poolVenue Venue.route route
      rw [he]
      rfl
    constructor
    · have h := g.platform A.valid A.bounded le_rfl rd
      rw [GField.res_refl, he] at h
      rw [hroute]
      exact h
    · have h := meter_arith A.valid A.bounded le_rfl hp.large g.budget g.anchor
        (.inr ⟨rd, rfl⟩)
      rw [GField.res_refl] at h
      exact h
    · rw [hroute]
      refine screen g hbad (fun x hx => ?_) hs ((show 2*T ≤ T^2 by nlinarith only [ht]).trans hs)
      exact lt_of_le_of_lt (hc ⟨x, hx, rfl⟩) (by linarith only [ht'])

public theorem get_harbor [PNT.SharpChebotarev] (hr : RestrictionThm)
    (hb : bad.Finite) :
    ∀ᶠ T in atTop, ∀ R, T ^ 2 ≤ R → ∀ K : GField,
      (∀ p : FinPlace ℚ, p ∉ bad → p.Unram K) → log (NumberField.rootDiscr K) ≤ R →
      ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (rate : ℝ), 0 < rate →
        Nonempty (Harbor K bad T R Ω rate) := by
  filter_upwards [get_pool hr hb] with T h R hs K hk hrd Ω _ _ rate hrate
  obtain ⟨r, b, A, exc, _, g⟩ := h R hs K hk hrd Ω rate hrate R le_rfl
  exact ⟨⟨r, b, A, poolVenue r A exc R, g⟩⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets
