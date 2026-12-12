module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLCompare
public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLDensity
public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalElliptic
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmUnitary

/-!
# Transfer

Semisimplicity inputs; then we deduce our JL results from
trace identities. One ramified place reduces to uniqueness
of extension of thin distributions. Piecing together identities
for singleton places gives the multi-place statements.

The LLC/SS input (JLSurj) is only used in JLResult.
-/

@[expose] public section
noncomputable section

open Nat (Primes)
open Function Filter Module
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Modularity

open scoped ComplexOrder in
theorem JLSS.assemblyStep [Definite.Theory] : JLSS where
  ss D := by
    obtain ⟨p, _, hp, hi⟩ := D.lattice.unitary
    exact D.adm.ss_form p (fun _ h => (hp _ h).ne') (fun g => ⟨1, fun x y => by rw [hi, one_mul]⟩)

namespace JL

theorem SplitSS.assemblyStep [Bridge] : SplitSS := by
  intro S
  obtain ⟨p, hp, hi⟩ := Bridge.unitary 2
  exact ((Bridge.adm 2).ss_form p hp (fun g => ⟨_, hi g⟩)).pull (GLAd.splitAway S).symm.surjective

variable {q : Primes}

/-! ## Trace of a character -/

namespace Line

abbrev triv (q : Primes) : Rep.{0} ℂ (Dq q) :=
  Rep.of (Representation.trivial ℂ (Dq q) ℂ)

private lemma adm_triv (q : Primes) : (triv q).IsAdm := by
  have : FiniteDimensional ℂ (triv q) := inferInstanceAs (FiniteDimensional ℂ ℂ)
  exact ⟨fun _ => .of_forall fun _ => rfl, fun _ _ => inferInstance⟩

variable {H : Subgroup (Dq q)}

private lemma triv_trace (h : H.IsCO) (d : Dq q) : (triv q).cosetTrace d H = 1 := by
  have top : (triv q).Fixed H = ⊤ := top_unique fun _ _ => fun _ => rfl
  change (triv q).cosetTrace 1 H = _
  rw [(adm_triv q).cosetTrace_one h, top, finrank_top]
  change (finrank ℂ ℂ : ℂ) = 1
  simp

abbrev rep (χ : SmChar (Dq q)) := (triv q).twist χ.toMonoidHom

private lemma adm (χ : SmChar (Dq q)) : (rep χ).IsAdm :=
  (adm_triv q).twist χ.lc

lemma trace_good (χ : SmChar (Dq q)) (h : H.IsCO) (hχ : ∀ x ∈ H, χ x = 1)
    (d : Dq q) : (rep χ).cosetTrace d H = χ d := by
  rw [rep, Rep.cosetTrace_twist _ _ hχ, triv_trace h, mul_one]
  rfl

lemma trace_bad (χ : SmChar (Dq q)) (hχ : ¬∀ x ∈ H, χ x = 1)
    (d : Dq q) : (rep χ).cosetTrace d H = 0 := by
  push Not at hχ
  obtain ⟨x, hx, hne⟩ := hχ
  have z (v : (rep χ).Fixed H) : v = 0 :=
    Subtype.ext (by
      have he : χ x * (v.val:ℂ) = 1 * (v.val:ℂ) := by
        rw [one_mul]
        exact (rep χ).mem_Fixed.mp v.2 x hx
      exact by_contra fun hv => hne (mul_right_cancel₀ hv he))
  have : Subsingleton ((rep χ).Fixed H) := ⟨fun v w => (z v).trans (z w).symm⟩
  exact Rep.cosetTrace_zero _ _ _

lemma thin (χ : SmChar (Dq q)) : Thin (rep χ).cosetTrace := by
  refine Thin.bounded (DistRule.trace (adm χ)) (Dq.center_not_open q)
    (fun z _ => ⟨‖χ z‖, fun J hj => ?_⟩)
  by_cases h : ∀ x ∈ J, χ x = 1
  · rw [trace_good χ hj h]
  · rw [trace_bad χ h, norm_zero]
    exact norm_nonneg _

end Line

private lemma co_le_unit {H : Subgroup (Dq q)} (hH : H.IsCO) : H ≤ Dq.U q := by
  let N := H.map (Dq.ordHom q)
  have hc : Continuous (Dq.ordHom q) := Dq.continuous_ord q
  have : Finite N := (hH.isCompact.image hc).finite_of_discrete.to_subtype
  intro x hx
  let y : N := ⟨Dq.ordHom q x, x, hx, rfl⟩
  exact congrArg Subtype.val ((isOfFinOrder_iff_eq_one y).mp (isOfFinOrder_of_finite y))

abbrev normChar (χ : GLq.X q) := SmChar.pull (Dq.nrd q) (Dq.continuous_nrd q) χ

private lemma unit_val {χ : GLq.X q} (hu : GLq.iner q χ = 1)
    {x : ℚ_[q]ˣ} (hx : ‖x.val‖ = 1) : χ x = 1 := by
  obtain ⟨y, rfl⟩ := (GLq.uq_range q x).mpr hx
  change GLq.iner q χ y = 1
  rw [hu, SmChar.one_apply]

private lemma normChar_unit {χ : GLq.X q} (hu : GLq.iner q χ = 1) :
    ∀ x ∈ Dq.U q, normChar χ x = 1 :=
  fun _ hx => unit_val hu ((Dq.mem_U_iff_norm q).mp hx)

private lemma normChar_unit_rev (surj : Dq.NrdSurjective) {χ : GLq.X q}
    (hu : ∀ x ∈ Dq.U q, normChar χ x = 1) : GLq.iner q χ = 1 := by
  ext y
  obtain ⟨x, hx⟩ := surj q (GLq.uq q y)
  rw [GLq.iner_apply, ← hx]
  exact hu x ((Dq.mem_U_iff_norm q).mpr ((GLq.uq_range ..).mp ⟨y, hx.symm⟩))

/-! ## Using richness -/

private lemma dense (hr : Match.Rich)
    (s : Set (GLq q)) (hs : s ∈ 𝓝 1) (t : Set (Dq q)) (ht : t ∈ 𝓝 1)
    (x) (hx : x ∉ Subgroup.center (Dq q)) (n : ℕ) :
    ∃ m ≥ n, ∃ g, ∃ K : Subgroup (GLq q),
      (K : Set (GLq q)) ⊆ s ∧
      (Dq.filtration q m : Set (Dq q)) ⊆ t ∧ TestPair g K x (Dq.filtration q m) := by
  obtain ⟨L, hL, e⟩ := Subgroup.exists_co hs
  obtain ⟨i, hi⟩ := Dq.filtration_basis q ht
  obtain ⟨m, hm, g, K, hk, h⟩ := hr hx _
    (hL.inf (GLq.co_Kp q ((4:ℕ).factorization q))) (max n i)
  exact ⟨m, (le_max_left ..).trans hm, g, K, fun _ hy => e (hk hy).1,
    fun _ hy => hi (Dq.filtration_antitone q ((le_max_right ..).trans hm) hy),
    h, le_trans hk inf_le_right⟩

private lemma determine (hr : Match.Rich)
    {v w : Dq q → Subgroup (Dq q) → ℂ} (hv : Thin v) (hw : Thin w)
    (test : ∀ g K d H, TestPair g K d H → v d H = w d H)
    {H} (hH : H.IsCO) (d) : v d H = w d H := by
  apply hv.uniqueness hw _ (Dq.co_filtration q) (Dq.filtration_antitone q)
    (fun _ => Dq.filtration_basis q) _ hH d
  intro x hx n
  obtain ⟨m, hm, g, K, _, _, he⟩ := dense hr _ univ_mem _ univ_mem x hx n
  exact ⟨m, hm, test g K x _ he⟩

variable {S : Finset Primes}

private lemma determineAll (hr : Match.Rich)
    {v w : DR S → (∀ q : S, Subgroup (Dq q)) → ℂ}
    (hv : SliceThin v) (hw : SliceThin w)
    (test : ∀ (g : ∀ q : S, GLq q) (K : ∀ q : S, Subgroup (GLq q)) d H,
      (∀ q : S, TestPair (g q) (K q) (d q) (H q)) → v d H = w d H) :
    ∀ d H, (∀ q, (H q).IsCO) → (∀ q, (H q).Normal) → v d H = w d H := by
  refine hv.uniqueness hw _ (fun q => Dq.co_filtration q) (fun _ _ => by infer_instance)
    (fun q => Dq.filtration_antitone q) (fun q _ => Dq.filtration_basis q)
    (fun _ d H => ∃ g K, TestPair g K d H) ?_ ?_
  · intro _ x hx n
    obtain ⟨m, hm, g, K, _, _, he⟩ := dense hr _ univ_mem _ univ_mem x hx n
    exact ⟨m, hm, g, K, he⟩
  · intro d H h
    choose g K he using h
    exact test g K d H he

variable [Packets] [Definite.Theory] [ProductTheory]

private lemma tadm (D : Definite S) (f : NF 0) : (D.transfer f).IsAdm :=
  D.adm.mult_adm (f.away_ai S)

/-! ## Single ramified place -/

namespace MumfordTate

variable (D : Definite {q}) (f : NF 0)

lemma adm : (D.transferOne f).IsAdm :=
  (tadm D f).pull (DR.atOne q).continuous (DR.atOne q).toHomeomorph.isOpenMap

lemma ss [JLSS] : (D.transferOne f).IsSS :=
  (D.adm.mult_ss (JLSS.ss D) (f.away_ai _)).pull (DR.atOne q).surjective

private abbrev ix (q : Primes) : ({q} : Finset Primes) := ⟨q, by simp⟩

private abbrev el (d : Dq q) : DR {q} := update 1 (ix q) d

private abbrev lev (H : Subgroup (Dq q)) :
    ∀ i : ({q} : Finset Primes), Subgroup (Dq i) :=
  update (fun i => Dq.U i) (ix q) H

private lemma expand (d : Dq q) {H} (hH : H.IsCO) :
    (D.transferOne f).cosetTrace d H =
      (D.transfer f).cosetTrace (el d) (box (lev H)) := by
  have hd : el d = DR.atOne q d := by
    apply (DR.atOne q).symm.injective
    rw [ContinuousMulEquiv.symm_apply_apply]
    exact update_self _ _ _
  have hlev : box (lev H) = H.comap (DR.atOne q).symm.toMonoidHom := by
    ext x
    rw [mem_box, Unique.forall_iff, show default = ix q from Subsingleton.elim ..]
    simp only [lev, update_self]
    rfl
  rw [hd, hlev]
  exact pull_trace (DR.atOne q).symm (tadm D f).smooth hH d

/-- Transport thinness through the singleton-product identification. -/
lemma thin [Density] : Thin (D.transferOne f).cosetTrace := by
  have h := Density.thin D _ (f.away_ai _) 1 _ (fun _ => Dq.co_U _)
    (fun _ => by infer_instance) (ix q)
  refine h.dominated (DistRule.trace (adm D f)) (fun z _ => ⟨1, one_pos, fun H hH => ?_⟩)
  rw [expand D f z hH, one_mul]

variable [TraceIdentity]

lemma transfer {g K d H} (h : TestPair g K d H) :
    (D.transferOne f).cosetTrace d H = -(f.loc q).cosetTrace g K := by
  let x : ∀ i : ({q} : Finset Primes), GLq i := update 1 (ix q) g
  let L : ∀ i : ({q} : Finset Primes), Subgroup (GLq i) := update ⊤ (ix q) K
  have hp : ∀ i, TestPair (x i) (L i) (el d i) (lev H i) := by
    intro i
    rw [Subsingleton.elim i (ix q)]
    simp only [x, L, el, lev, update_self]
    exact h
  rw [expand D f d h.1.co_H, TraceIdentity.transfer D (Finset.singleton_nonempty q) f hp,
    Fintype.prod_subsingleton _ (ix q)]
  simp only [x, L, update_self]

variable [Density] (hr : Match.Rich)

include hr

lemma independent [JLSS] (D' : Definite {q}) :
    (D.transferOne f).IsEquiv (D'.transferOne f) :=
  (adm D f).isEquiv_of_cosetTrace (ss D f) (adm D' f) (ss D' f)
    (fun _ hH => determine hr (thin D f) (thin D' f)
      (fun _ _ _ _ h => by rw [transfer D f h, transfer D' f h]) hH)

/-- Unramified twisting compatibility.
The twisted character remains thin (unramified is convenient
on both sides); off-center we compare using det = norm. -/
lemma twist [JLSS] (D' : Definite {q}) (f' : NF 0)
    {χ : GLq.X q} (hu : GLq.iner q χ = 1)
    (he : (f.loc q).IsEquiv (GLq.twist (f'.loc q) χ)) :
    (D.transferOne f).IsEquiv ((D'.transferOne f').twist (normChar χ).toMonoidHom) := by
  let π := D'.transferOne f'
  let π' := π.twist (normChar χ).toMonoidHom
  have a : π'.IsAdm := (adm D' f').twist (normChar χ).lc
  have tr (d) {H} (hH : H.IsCO) :
      π'.cosetTrace d H = χ (Dq.nrd q d) * π.cosetTrace d H :=
    π.cosetTrace_twist _ (fun _ hx => normChar_unit hu _ (co_le_unit hH hx)) _
  have th : Thin π'.cosetTrace := by
    refine (thin D' f').dominated (DistRule.trace a) (fun z _ =>
      ⟨‖χ (Dq.nrd q z)‖, norm_pos_iff.mpr (χ.ne_zero _), fun H hH => ?_⟩)
    rw [tr z hH, norm_mul]
  refine (adm D f).isEquiv_of_cosetTrace (ss D f) a ((ss D' f').twist _) (fun _ hJ =>
    determine hr (thin D f) th ?_ hJ)
  intro g K d H h
  have hk (x : GLq q) (hx : x ∈ K) : χ x.det = 1 :=
    unit_val hu ((GLq.mem_K ..).mp (h.1.le_K hx)).2
  rw [tr d h.1.co_H, transfer D f h, transfer D' f' h,
    he.cosetTrace (f.generic q).ai.smooth h.1.co_K.isCompact g,
    GLq.twist, Rep.cosetTrace_twist, ← h.1.det, mul_neg]
  · rfl
  · exact hk

variable [GLq.EllipticTrace]

lemma ps {α β} (hp : GLq.IsPS (f.loc q) α β) : Subsingleton (D.transferOne f) := by
  apply (adm D f).subsingleton_of_cosetTrace
  intro _ hH
  exact determine hr (thin D f) Thin.zero (fun _ _ _ _ h => by
    rw [transfer D f h, GLq.EllipticTrace.ps hp h.1.co_K h.1.elliptic, neg_zero]) hH _

/-- Special case: compare against the character line,
using the Steinberg trace computation on elliptic cosets.
For ramified twists too; here we use a subfamily of matches. -/
lemma st_trace {χ} (hs : GLq.IsSt (f.loc q) χ)
    {H} (hH : H.IsCO) (d : Dq q) :
    (D.transferOne f).cosetTrace d H = (Line.rep (normChar χ)).cosetTrace d H := by
  apply (thin D f).uniqueness (Line.thin _) _ (Dq.co_filtration q)
    (Dq.filtration_antitone q) (fun _ => Dq.filtration_basis q) _ hH d
  intro x hx n
  have hd : ∀ᶠ x in 𝓝 1, normChar χ x = 1 := by simpa using (normChar χ).lc.eventually_eq 1
  have hk : ∀ᶠ x : GLq q in 𝓝 1, χ x.det = 1 := by
    have c : Tendsto (fun x : GLq q => x.det) (𝓝 1) (𝓝 1) := by
      simpa using (Matrix.GeneralLinearGroup.continuous_det.continuousAt
        (x := (1 : GLq q))).tendsto
    simpa using c.eventually (χ.lc.eventually_eq 1)

  obtain ⟨m, hm, g, K, k, l, h⟩ := dense hr _ hk _ hd x hx n
  refine ⟨m, hm, ?_⟩
  rw [transfer D f h,
    GLq.EllipticTrace.st (f.generic q) hs h.1.co_K (fun _ hy => k hy) h.1.elliptic,
    Line.trace_good _ h.1.co_H (fun _ hy => l hy), neg_neg, h.1.det]
  rfl

lemma st_fixed {χ} (hs : GLq.IsSt (f.loc q) χ)
    {H} (hH : H.IsCO) :
    (D.transferOne f).Fixed H ≠ ⊥ ↔ ∀ x ∈ H, normChar χ x = 1 := by
  rw [← Submodule.nontrivial_iff_ne_bot, ← (adm D f).cosetTrace_one_ne_zero hH,
    st_trace D f hr hs hH]
  by_cases h : ∀ x ∈ H, normChar χ x = 1
  · rw [Line.trace_good _ hH h, map_one]
    exact iff_of_true one_ne_zero h
  · rw [Line.trace_bad _ h]
    exact iff_of_false (not_not.mpr rfl) h

end MumfordTate

theorem assemblyStepSingle [JLSS] [TraceIdentity] [Density] [GLq.EllipticTrace]
    (hr : Match.Rich) : JLSingle where
  adm := MumfordTate.adm
  independent D D' f := MumfordTate.independent D f hr D'
  unit_equiv {q} D D' {f g χ} hu he := by
    refine ((MumfordTate.twist D f hr D' g hu he).res' _).trans ?_
    refine ⟨Representation.Equiv.mk (LinearEquiv.refl ℂ (D'.transferOne g)) (fun x => ?_)⟩
    rw [Rep.res'_ρ, Rep.res'_ρ, Rep.twist_ρ, SmChar.coe_toMonoidHom, normChar_unit hu _ x.2,
      one_smul]
    rfl
  ps {_} D {_ _ _} hp := MumfordTate.ps D _ hr hp
  st_unit {_} D {_ _} hs hu := (MumfordTate.st_fixed D _ hr hs (Dq.co_U _)).mpr (normChar_unit hu)

/-! ## Several ramified places -/

section
omit [Packets] [Definite.Theory] [ProductTheory]

private lemma oneLevel {π : Rep.{0} ℂ (Dq q)} (h : π.IsSmooth) (v) :
    ∃ H, H.IsCO ∧ H.Normal ∧ v ∈ π.Fixed H ∧
      (v ∈ π.Fixed (Dq.U q) → H = Dq.U q) := by
  by_cases hu : v ∈ π.Fixed (Dq.U q)
  · exact ⟨_, Dq.co_U _, inferInstance, hu, fun _ => rfl⟩
  obtain ⟨n, hn⟩ := Dq.filtration_basis q (h v)
  exact ⟨_, Dq.co_filtration q n, inferInstance, π.mem_Fixed.mpr (fun _ hx => hn hx),
    fun he => (hu he).elim⟩

private lemma getLevel {π : Rep.{0} ℂ (DR S)} (h : π.IsSmooth) (v) :
    ∃ H, (∀ q, (H q).IsCO) ∧ (∀ q, (H q).Normal) ∧ v ∈ π.Fixed (box H) ∧
      ∀ q, v ∈ (π.pull (DR.single q)).Fixed (Dq.U q) → H q = Dq.U q := by
  choose H hc hn hv hu using fun q => oneLevel (h.pull (DR.continuous_single q)) v
  refine ⟨H, hc, hn, ?_, hu⟩
  rw [← Rep.le_stab]
  refine Subgroup.pi_le_iff.mpr (fun q => ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact Rep.mem_Fixed _ |>.mp (hv q) _ hx

private lemma nt_of_fixed {V : Type} [AddCommGroup V] [Module ℂ V] {W : Submodule ℂ V}
    (h : W ≠ ⊥) : Nontrivial V := by
  obtain ⟨v, _, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨⟨v, 0, hne⟩⟩

private lemma fixed_ne {V : Type} [AddCommGroup V] [Module ℂ V] {W : Submodule ℂ V}
    {v : V} (hne : v ≠ 0) (hv : v ∈ W) : W ≠ ⊥ := by
  rintro rfl
  exact hne hv

end

variable [TraceIdentity] [Density]

namespace Many

variable (hr : Match.Rich) (D : Definite S) (hs : Odd S.card)

include hr hs

omit [Packets] in
lemma packet (τ : Rep.{0} ℂ (GLAd.Away S)) (ht : τ.IsAI)
    (nc : ∃ x y, ¬Commute (τ.ρ x) (τ.ρ y)) (nt : Nontrivial (D.M τ)) :
    ∃ f : NF 0, τ.IsEquiv (f.away S) := by
  by_contra ha
  obtain ⟨v, hv⟩ := exists_ne (0 : D.M τ)
  have a := D.adm.mult_adm ht
  obtain ⟨H, hc, hn, hf, _⟩ := getLevel a.smooth v
  have hne := fixed_ne hv hf
  rw [← Submodule.nontrivial_iff_ne_bot, ← a.cosetTrace_one_ne_zero (co_box hc)] at hne
  exact hne (determineAll hr (Density.thin D τ ht) SliceThin.zero
    (fun _ _ _ _ => TraceIdentity.outside D (Finset.card_pos.mp hs.pos) τ ht nc ha)
    1 H hc hn)

variable (E : ∀ q : S, Definite {q.val}) (f : NF 0)

/-- Character factorization on normal-level boxes. -/
lemma factor (d : DR S) {H : ∀ q : S, Subgroup (Dq q)}
    (hc : ∀ q, (H q).IsCO) (hn : ∀ q, (H q).Normal) :
    (D.transfer f).cosetTrace d (box H) =
      ∏ q : S, ((E q).transferOne f).cosetTrace (d q) (H q) := by
  refine determineAll hr (Density.thin D _ (f.away_ai S))
    (SliceThin.product (fun q => MumfordTate.thin (E q) f)) ?_ d H hc hn
  intro g K d H h
  simp_rw [fun q => MumfordTate.transfer (E q) f (h q)]
  rw [TraceIdentity.transfer D (Finset.card_pos.mp hs.pos) f h,
    Finset.prod_neg, Finset.card_univ, Fintype.card_coe, hs.neg_one_pow, neg_one_mul]

lemma fixed {H : ∀ q : S, Subgroup (Dq q)}
    (hc : ∀ q, (H q).IsCO) (hn : ∀ q, (H q).Normal) :
    (D.transfer f).Fixed (box H) ≠ ⊥ ↔
      ∀ q : S, ((E q).transferOne f).Fixed (H q) ≠ ⊥ := by
  rw [← Submodule.nontrivial_iff_ne_bot, ← (tadm D f).cosetTrace_one_ne_zero (co_box hc),
    factor hr D hs E f 1 hc hn, Finset.prod_ne_zero_iff]
  simp [fun q => (MumfordTate.adm (E q) f).cosetTrace_one_ne_zero (hc q), Submodule.nontrivial_iff_ne_bot]

lemma nt :
    Nontrivial (D.transfer f) ↔ ∀ q : S, Nontrivial ((E q).transferOne f) := by
  constructor
  · intro h q
    obtain ⟨v, hv⟩ := exists_ne (0 : D.transfer f)
    obtain ⟨H, hc, hn, hf, _⟩ := getLevel (tadm D f).smooth v
    exact nt_of_fixed ((fixed hr D hs E f hc hn).mp (fixed_ne hv hf) q)
  · intro h
    choose v hv using fun q => exists_ne (0 : (E q).transferOne f)
    choose H hc hn hf _ using fun q => oneLevel (MumfordTate.adm (E q) f).smooth (v q)
    exact nt_of_fixed ((fixed hr D hs E f hc hn).mpr fun q => fixed_ne (hv q) (hf q))

lemma unit {q : S} (h : (D.transferAt f q).Fixed (Dq.U q) ≠ ⊥) :
    ((E q).transferOne f).Fixed (Dq.U q) ≠ ⊥ := by
  obtain ⟨v, hu, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨H, hc, hn, hf, e⟩ := getLevel (tadm D f).smooth v
  rw [← e q hu]
  exact (fixed hr D hs E f hc hn).mp (fixed_ne hv hf) q

variable [GLq.EllipticTrace]

include E in
lemma st_pos {q : S} {χ} (hst : GLq.IsSt (f.loc q) χ)
    (x : Dq q) (hx : 1 ≤ ‖normChar χ x‖) (v) :
    (D.transferAt f q).ρ x v = normChar χ x • v := by
  -- Trace at one box containing v.
  obtain ⟨H, hc, hn, hv, _⟩ := getLevel (tadm D f).smooth v
  let d := DR.single q x
  have hd : d ∈ Subgroup.normalizer (box H : Set (DR S)) := by
    have : (box H).Normal :=
      ⟨fun _ h _ => mem_box.mpr (fun i => (hn i).conj_mem _ (mem_box.mp h i) _)⟩
    rw [Subgroup.normalizer_eq_top]
    trivial
  apply (Msat D (f.away_ai S) (co_box hc) hd).2 _ hx _ v hv
  rw [factor hr D hs E f d hc hn, factor hr D hs E f 1 hc hn,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ q),
    ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ q), mul_assoc]
  apply congrArg₂ (· * ·)
  · refine Finset.prod_congr rfl fun j hj => ?_
    have : d j = 1 := Pi.mulSingle_eq_of_ne (Finset.mem_erase.mp hj).1 _
    rw [this, Pi.one_apply]
  · rw [MumfordTate.st_trace (E q) f hr hst (hc q), MumfordTate.st_trace (E q) f hr hst (hc q),
      Pi.one_apply, show d q = x from DR.single_same _ _]
    by_cases hu : ∀ x ∈ H q, normChar χ x = 1
    · rw [Line.trace_good _ (hc q) hu, Line.trace_good _ (hc q) hu, map_one, one_mul]
    · rw [Line.trace_bad _ hu, Line.trace_bad _ hu, zero_mul]

include E in
/-- Two-sided trace saturation. The large-scalar direction
uses character factorization to compute the trace on invariants
under any normal box, via the one-place special formula. -/
lemma st {q : S} {χ} (hst : GLq.IsSt (f.loc q) χ)
    (x : Dq q) (v) :
    (D.transferAt f q).ρ x v = normChar χ x • v := by
  rcases le_total 1 ‖normChar χ x‖ with hx | hx
  · exact st_pos hr D hs E f hst x hx v
  · have hx' : 1 ≤ ‖normChar χ x⁻¹‖ := by
      rw [map_inv, norm_inv, one_le_inv₀ (norm_pos_iff.mpr ((normChar χ).ne_zero _))]
      exact hx
    have e := st_pos hr D hs E f hst x⁻¹ hx' ((D.transferAt f q).ρ x v)
    rw [← End.mul_apply, ← map_mul, inv_mul_cancel, map_one, End.one_apply, map_inv] at e
    conv_rhs => rw [e, smul_smul, mul_inv_cancel₀ ((normChar χ).ne_zero _), one_smul]

end Many

/-! ## Return from LLC -/

variable [GLq.Classify] [GLq.EllipticTrace] [JLSurj]

namespace MumfordTate

variable (hr : Match.Rich) (E : Definite {q}) (f : NF 0)

include hr

lemma nt :
    Nontrivial (E.transferOne f) ↔
      (∃ χ, GLq.IsSt (f.loc q) χ) ∨ GLq.Super (f.loc q) := by
  constructor
  · intro h
    rcases GLq.Classify.cases (f.generic q) with ⟨χ, _, hp | hs⟩|hs
    · exact (not_nontrivial_iff_subsingleton.mpr (ps E f hr hp) h).elim
    · exact .inl ⟨χ, hs.1⟩
    · exact .inr hs
  · rintro (⟨χ, hs⟩|hs)
    · obtain ⟨H, hH, h⟩ := Subgroup.exists_co ((normChar χ).lc.eventually_eq 1)
      exact nt_of_fixed ((st_fixed E f hr hs hH).mpr (fun _ hx => (h hx).trans (map_one _)))
    · exact (JLSurj.super E hs).1

lemma unit (surj : Dq.NrdSurjective)
    (h : (E.transferOne f).Fixed (Dq.U q) ≠ ⊥) :
    ∃ χ, GLq.IsSt (f.loc q) χ ∧ GLq.iner q χ = 1 := by
  rcases (nt hr E f).mp (nt_of_fixed h) with ⟨χ, hs⟩|hs
  · exact ⟨χ, hs, normChar_unit_rev surj ((st_fixed E f hr hs (Dq.co_U q)).mp h)⟩
  · exact (h (JLSurj.super E hs).2).elim

end MumfordTate

theorem assemblyStepResult (hr : Match.Rich) (surj : Dq.NrdSurjective) : JLResult := by
  have (q : Primes) : Nonempty (Definite {q}) :=
    Definite.Theory.nonempty (by simp)
  let E (S : Finset Primes) (q : S) := Classical.choice (this q.val)
  refine ⟨Many.packet hr, ?_, ?_, ?_⟩
  · intro S D hs f
    rw [Many.nt hr D hs (E S) f]
    exact (forall_congr' (fun q => MumfordTate.nt hr (E S q) f)).trans Subtype.forall
  · intro S D hs f q h
    exact MumfordTate.unit hr _ f surj (Many.unit hr D hs (E S) f h)
  · intro S D hs f q χ h
    exact Many.st hr D hs (E S) f h

end JL
end OAI.NumberTheory.Transcendence.Modularity
