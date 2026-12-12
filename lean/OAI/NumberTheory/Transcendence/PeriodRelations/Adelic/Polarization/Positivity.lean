module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.AnalyticHodge

/-!
# Propagation of positivity and paint
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization

open Groups Matrix
open scoped ComplexOrder

open AlgebraicGeometry Cell MumfordTate GaussManin RSys Module
open Filter Topology MatrixAnalytic
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {F : Family qbar d} {n : Type} [DecidableEq n] [Fintype n]
variable {op : AddMonoid.End F.DR} {e : F.Frame n} {a w : ℤ} {ρ : F.R →+* ℂ} {A : Sky n}

lemma const_nonnegative {c d : ℂ} (h : ∀ r : ℝ, 0 ≤ c + r * d) : d = 0 := by
  simp [Complex.nonneg_iff] at h
  apply Complex.ext
  · change d.re = 0
    by_contra ne
    have := (h ((-c.re - 1) / d.re)).1
    rw [div_mul_cancel₀ _ ne] at this
    linarith
  · rw [Complex.zero_im]
    linarith [(h 0).2,(h 1).2]

lemma sesq_nonnegative {c a b : ℂ} (h : ∀ t : ℂ, 0 ≤ c + t * a + star t * b) : a = 0 := by
  have s : a + b = 0 := const_nonnegative (c := c) fun r ↦ by simpa [mul_add,add_assoc] using h r
  have d : Complex.I * (a - b) = 0 := const_nonnegative (c := c) fun r ↦ by
    convert h (r * Complex.I) using 1
    simp; ring
  linear_combination (norm := ring) s / 2 + (mul_eq_zero.mp d).resolve_left Complex.I_ne_zero / 2

section
omit [DecidableEq n]
variable {Z : Sub n} {M : Matrix n n ℂ}

lemma null_radical (h : ∀ x ∈ Z, 0 ≤ star x ⬝ᵥ M *ᵥ x)
    {x y} (hx : x ∈ Z) (hy : y ∈ Z) (q : star x ⬝ᵥ M *ᵥ x = 0) :
    star y ⬝ᵥ M *ᵥ x = 0 := by
  apply sesq_nonnegative (c := star y ⬝ᵥ M *ᵥ y) (b := star x ⬝ᵥ M *ᵥ y)
  intro t
  simpa [mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,q,smul_eq_mul,add_right_comm] using h _ (Z.add_mem hy (Z.smul_mem t hx))

def Strong (Z : Sub n) (M : Matrix n n ℂ) : Prop :=
  ∀ x ∈ Z, x ≠ 0 → 0 < (star x ⬝ᵥ M *ᵥ x).re

lemma strong_open (Z : Sub n) : IsOpen {M | Strong Z M} := by
  rw [isOpen_iff_mem_nhds]
  intro M hM
  let V := {p : Matrix n n ℂ × Z | 0 < (star p.2.val ⬝ᵥ p.1 *ᵥ p.2.val).re}
  have vo : IsOpen V := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨u,_,ho,_,mu,sp,h⟩ := generalized_tube_lemma (isCompact_singleton (x := M))
    (isCompact_sphere (0 : Z) 1) vo (by
      rintro ⟨_,x⟩ ⟨rfl,hx⟩
      exact hM x.val x.property (fun eq ↦ by obtain rfl : x = 0 := Subtype.ext eq; simp at hx))
  filter_upwards [ho.mem_nhds (mu rfl)] with B hb
  intro x hx ne
  let r := ‖x‖⁻¹
  have spx : (⟨(r : ℂ) • x, Z.smul_mem _ hx⟩ : Z) ∈ Metric.sphere 0 1 := by
    simp [norm_smul,r,ne]
  have p : 0 < (star ((r : ℂ) • x) ⬝ᵥ B *ᵥ ((r : ℂ) • x)).re :=
    h (a := (B,_)) ⟨hb,sp spx⟩
  simp [smul_dotProduct,dotProduct_smul,mulVec_smul] at p
  have nr : 0 ≤ r := by unfold r; positivity
  exact pos_of_mul_pos_right (pos_of_mul_pos_right p nr) nr

variable {Δ V : Set ℂ}

lemma strong_identity (ho : IsOpen Δ) (hc : IsPreconnected Δ)
    {B : ℂ → Matrix n n ℂ} (an : AnalyticOnNhd ℝ B Δ)
    (big : Big V) (sub : V ⊆ Δ)
    (pos : ∀ z ∈ V, ∀ x ∈ Z, x ≠ 0 → 0 < star x ⬝ᵥ B z *ᵥ x)
    (rad : ∀ z ∈ Δ, ∀ x ∈ Z, (∀ y ∈ Z, star y ⬝ᵥ B z *ᵥ x = 0) → x = 0) :
    ∀ z ∈ Δ, ∀ x ∈ Z, x ≠ 0 → 0 < star x ⬝ᵥ B z *ᵥ x := by
  have ax (x) : AnalyticOnNhd ℝ (fun z ↦ star x ⬝ᵥ B z *ᵥ x) Δ :=
    fun _ hz ↦ analyticAt_const.dotProduct ((an _ hz).matrix_mulVec analyticAt_const)
  have im (x) (hx : x ∈ Z) (ne : x ≠ 0) :
      Set.EqOn (fun _ ↦ 0) (fun z ↦ Complex.imCLM (star x ⬝ᵥ B z *ᵥ x)) Δ :=
    big.identity sub ho hc (fun _ _ ↦ analyticAt_const)
      (fun _ hz ↦ (Complex.imCLM.analyticAt _).comp (ax x _ hz))
      (fun _ hz ↦ (Complex.pos_iff.mp (pos _ hz x hx ne)).2)
  let D := Δ ∩ {z | Strong Z (B z)}
  suffices Δ ⊆ D from fun z hz x hx ne ↦
    Complex.pos_iff.mpr ⟨(this hz).2 _ hx ne,im x hx ne hz⟩
  obtain ⟨z,hz⟩ := big.nonempty
  refine hc.subset_of_closure_inter_subset (u := D) ?_ ⟨z,sub hz,sub hz,
    fun x hx ne ↦ (Complex.pos_iff.mp (pos z hz x hx ne)).1⟩ ?_
  · rw [isOpen_iff_mem_nhds]
    exact fun t ht ↦ inter_mem (ho.mem_nhds ht.1)
      ((an t ht.1).continuousAt ((strong_open Z).mem_nhds ht.2))
  · rintro t ⟨cl,ht⟩
    have nn (x) (hx : x ∈ Z) : 0 ≤ star x ⬝ᵥ B t *ᵥ x := by
      rcases eq_or_ne x 0 with rfl|ne
      · simp
      refine Complex.nonneg_iff.mpr ⟨?_,im x hx ne ht⟩
      by_contra! neg
      obtain ⟨v,hv,h⟩ := mem_closure_iff_nhds.mp cl _
        ((Complex.continuous_re.continuousAt.comp (ax x t ht).continuousAt) (gt_mem_nhds neg))
      exact not_lt_of_ge (h.2 x hx ne).le hv
    refine ⟨ht,fun x hx ne ↦ (Complex.pos_iff.mp ?_).1⟩
    exact lt_of_le_of_ne (nn x hx) fun eq ↦
      ne (rad t ht x hx fun _ hy ↦ null_radical nn hx hy eq.symm)

lemma positive_quot (ho : IsOpen Δ) (hc : IsPreconnected Δ)
    {B : ℂ → Matrix n n ℂ} (an : AnalyticOnNhd ℝ B Δ)
    (big : Big V) (sub : V ⊆ Δ) {J : Sub n} (le : J ≤ Z)
    (pos : ∀ z ∈ V, ∀ x ∈ Z, x ∉ J → 0 < star x ⬝ᵥ B z *ᵥ x)
    (right : ∀ z ∈ Δ, ∀ x ∈ Z, (∀ y ∈ Z, star y ⬝ᵥ B z *ᵥ x = 0) ↔ x ∈ J)
    (left : ∀ z ∈ Δ, ∀ y ∈ J, ∀ x ∈ Z, star y ⬝ᵥ B z *ᵥ x = 0) :
    ∀ z ∈ Δ, ∀ x ∈ Z, x ∉ J → 0 < star x ⬝ᵥ B z *ᵥ x := by
  obtain ⟨K,c⟩ := J.exists_isCompl
  let P := Z ⊓ K
  have sp : P ⊔ J = Z := by rw [show P = _ from rfl, inf_sup_assoc_of_le _ le, c.symm.sup_eq_top, inf_top_eq]
  have zero (x) (hx : x ∈ P) (j : x ∈ J) : x = 0 := by
    have : x ∈ J ⊓ K := ⟨j,hx.2⟩
    rwa [c.inf_eq_bot, Submodule.mem_bot] at this
  have rad (z) (hz : z ∈ Δ) (x) (hx : x ∈ P)
      (h : ∀ y ∈ P, star y ⬝ᵥ B z *ᵥ x = 0) : x = 0 := by
    refine zero x hx ((right z hz x hx.1).mp ?_)
    intro y hy
    obtain ⟨p,hp,j,hj,rfl⟩ := Submodule.mem_sup.mp (sp.ge hy)
    rw [star_add,add_dotProduct,h p hp,left z hz j hj x hx.1,add_zero]
  intro z hz x hx xj
  obtain ⟨p,hp,j,hj,rfl⟩ := Submodule.mem_sup.mp (sp.ge hx)
  have pn : p ≠ 0 := by rintro rfl; exact xj (by rwa [zero_add])
  rw [star_add,add_dotProduct,left z hz j hj _ hx,add_zero,mulVec_add,dotProduct_add,
    (right z hz j (le hj)).mpr hj p hp.1,add_zero]
  exact strong_identity (Z := P) ho hc an big sub
    (fun t ht u hu ne ↦ pos t ht u hu.1 (mt (zero u hu) ne)) rad z hz p hp pn

end

/-! ## Sun diffuses paint -/

lemma analytic_dup {p : ℂ → GL n ℂ} {z : ℂ} (a : ℂˣ)
    (h : AnalyticAt ℝ (fun t ↦ (p t).val) z) :
    AnalyticAt ℝ (fun t ↦ (dup (p t) a).val) z := by
  simp only [dup, glSum_val, gl_smul_val, glDual_val]
  exact h.fromBlocks analyticAt_const analyticAt_const
    (analyticAt_const.fun_smul (analytic_inv_GL h).matrix_transpose)

variable {U V : Set ℂ}

/-- A fixed relation polarizing through a patch
on a big set polarizes everywhere. -/
lemma paint_extend (ho : IsOpen U) (hc : IsPreconnected U)
    {L : Lag n} {T : ℂ → HT → GL n ℂ} (an : ∀ t, AnalyticOnNhd ℝ (fun z ↦ (T z t).val) U)
    (big : Big V) (sub : V ⊆ U) {J Z : Sub n}
    (paint : ∀ z ∈ V, Paint w J Z (T z) L) :
    ∀ z ∈ U, Paint w J Z (T z) L := by
  obtain ⟨z₀,hz₀⟩ := big.nonempty
  have p := paint z₀ hz₀
  have st (z) (hz : z ∈ U) (t) : glSub (dup (T z t) (charge w t)) L = L := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ (finrank_glSub ..)
    rintro _ ⟨x,hx,rfl⟩
    rw [← dotPerp_dotPerp L, mem_dotPerp]
    intro y hy
    have ax : AnalyticOnNhd ℝ (fun z ↦ y ⬝ᵥ (dup (T z t) (charge w t)).val *ᵥ x) U :=
      fun _ hu ↦ analyticAt_const.dotProduct ((analytic_dup _ (an t _ hu)).matrix_mulVec analyticAt_const)
    rw [dotProduct_comm]
    exact big.identity sub ho hc ax (fun _ _ ↦ analyticAt_const)
      (fun u hu ↦ mem_dotPerp.mp hy _ (((paint u hu).stable t).le ⟨_,hx,rfl⟩)) hz
  let C (z) := T z weilParam
  have cz (z) (hz : z ∈ U) {x} (hx : x ∈ Z) : (C z).val *ᵥ x ∈ Z := by
    rw [← p.full, ← st z hz weilParam, view_dup, p.full]
    exact ⟨_,hx,rfl⟩
  have cj (z) (hz : z ∈ U) (x) : (C z).val *ᵥ x ∈ J ↔ x ∈ J := by
    rw [← p.toInk.radical_left, ← p.toInk.radical_left]
    have eq := gl_mem_glSub (a := dup (T z weilParam) (charge w weilParam))
      (S := L) (v := x ⊕ᵥ 0)
    rwa [dup_mulVec, mulVec_zero, st z hz] at eq
  have sz {x} (hx : x ∈ Z) : star x ∈ Z := by
    obtain ⟨ξ,hξ⟩ := mem_view.mp (p.full.ge hx)
    exact p.bound (p.toInk.conj hξ)
  have sj {x} (hx : x ∈ J) : star x ∈ J := by
    have := p.toInk.conj (p.back hx)
    rwa [star_zero,p.toInk.radical_left] at this
  obtain ⟨B,showB⟩ := exists_shows p.defined
  let Q := B.map (algebraMap ℚ ℂ)
  have form := p.form showB
  have positive : ∀ z ∈ U, ∀ x ∈ Z, x ∉ J → 0 < star x ⬝ᵥ (Q * (C z).val) *ᵥ x := by
    refine positive_quot ho hc
      (fun _ hz ↦ analyticAt_const.matrix_mul (an weilParam _ hz))
      big sub p.toInk.le ?_ ?_ ?_
    · intro z hz x hx hj
      rw [← mulVec_mulVec]
      exact ((paint z hz).form showB).pos x hx hj
    · intro z hz x hx
      simp only [← mulVec_mulVec]
      rw [← cj z hz x, ← form.radical _ (cz z hz hx)]
      exact ⟨fun h y hy ↦ star_star y ▸ h _ (sz hy),fun h y hy ↦ h _ (sz hy)⟩
    · intro z hz y hy x hx
      unfold Q
      rw [← mulVec_mulVec, form.sym _ (sz (p.toInk.le hy)) _ (cz z hz hx),
        (form.radical _ (sz (p.toInk.le hy))).mpr (sj hy) _ (cz z hz hx),mul_zero]
  intro z hz
  refine ⟨p.toInk,st z hz,?_⟩
  intro x ξ hx hj
  have := positive z hz x (p.bound hx) (mt (p.rad hx).mpr hj)
  unfold Q at this
  rw [← mulVec_mulVec, dotProduct_comm, p.sym (p.show_mem showB (cz z hz (p.bound hx))) (p.toInk.conj hx)] at this
  exact this

omit [DecidableEq n] in
lemma count_defined :
    Set.Countable {L : Sub n | DefinedOver ℚ (SetLike.coe L)} := by
  classical
  let f : (Σ k : ℕ, Matrix n (Fin k) ℚ) → Sub n :=
    fun b ↦ (b.2.map (algebraMap ℚ ℂ)).mulVecLin.range
  have (k : ℕ) : Countable (Matrix n (Fin k) ℚ) := by unfold Matrix; infer_instance
  refine (Set.countable_range f).mono ?_
  rintro L (h : DefinedOver _ _)
  obtain ⟨M,hM,_,eM⟩ := h.exists_minj_range (Fintype.card_fin _).symm
  obtain ⟨b,rfl⟩ := isRationalPoint_matrix_iff_range.mp hM
  exact ⟨⟨_,b⟩,eM⟩

variable [ArchTateTheory] [HodgePolar] [Marked.GenericSources] [Spread.BasicFacts.{0}]
variable {σ : qbar →+* ℂ}

lemma Sun.clear (s : Sun e a σ U) (h : Dawn op e a)
    (G : Stripe F.R (n ⊕ n))
    (big : Big {z | z ∈ U ∧ Valid w (s.X z) (G.val (s.ev z))}) :
    ∃ L, ∀ z ∈ U, (prism w (s.X z)).symm (G.val (s.ev z)) = L ∧
      Valid w (s.X z) (G.val (s.ev z)) := by
  have : Countable {L : Lag n // DefinedOver ℚ (SetLike.coe L)} := (count_defined (n := n ⊕ n)).to_subtype
  obtain ⟨⟨L,_⟩,v⟩ := big.select
    (fun (L : {L : Lag n // DefinedOver ℚ (SetLike.coe L)}) z ↦
      z ∈ U ∧ G.val (s.ev z) = prism w (s.X z) L ∧ Valid w (s.X z) (G.val (s.ev z)))
    (fun z hz ↦ ⟨⟨_,hz.2.paint.defined⟩,hz.1,
      ((prism w (s.X z)).apply_symm_apply _).symm,hz.2⟩)
  have eq (z) (hz : z ∈ U) : G.val (s.ev z) = prism w (s.X z) L :=
    s.static G L _ (fun _ ht ↦ analytic_dup _ (s.period ht).restrictScalars)
      v (fun _ ht ↦ ht.1) (fun _ ht ↦ ht.2.1) z hz
  refine ⟨L, fun z hz ↦ ?_⟩
  rw [eq z hz, valid_prism, s.weight z hz, s.weight z hz]
  refine ⟨OrderIso.symm_apply_apply .., paint_extend s.opn s.conn.2 (s.action h)
    v (fun _ ht ↦ ht.1) ?_ z hz⟩
  intro t ht
  rw [← s.weight t ht.1, ← s.weight t ht.1, ← valid_prism, ← eq t ht.1]
  exact ht.2.2

lemma Dawn.G (h : Dawn op e a) (w) :
    ∃ G : Stripe F.R (n ⊕ n), ∀ ρ A, Fiber e a ρ A → Valid w A (G.val ρ) := by
  have := count_R F
  refine h.universal _ ?_ ?_ ?_
  · intro z hz
    obtain ⟨_,G,v⟩ := generic h.framed e a w hz
    exact ⟨G,fun _ _ ha ez ↦ (v _ _ ha ez).2⟩
  · exact fun _ _ _ _ ha hb ↦ ha.revalid hb
  · intro G σ U s big z hz
    obtain ⟨_,v⟩ := s.clear h G big
    exact (v z hz).2

structure Bow (e : F.Frame n) (a w : ℤ) (S : Stripe F.R n) (β : Matrix n n F.R) : Prop where
  val (ρ : F.R →+* ℂ) (A : Sky n) : Fiber e a ρ A →
    S.val ρ = weight A w ∧ ∃ B, Polar A w (β.map ρ) B
  clear {σ : qbar →+* ℂ} {U : Set ℂ} (s : Sun e a σ U) :
    ∃ B, ∀ z ∈ U, ∀ A, Fiber e a (s.ev z) A → (s.X z).P = A.P →
      Polar A w (β.map (s.ev z)) B

lemma Dawn.bow (h : Dawn op e a) (w) :
    ∃ S β, Bow e a w S β := by
  obtain ⟨S,hS⟩ := h.W w
  obtain ⟨G,hG⟩ := h.G w
  obtain ⟨β,hβ⟩ := S.bundle_form G (hasPoints F) (by
    intro τ
    obtain ⟨X,hX⟩ := exists_fiber h.framed e a τ
    exact (hG τ X hX).view_eq.trans (hS τ X hX).symm)
  let graph (τ) (X : Sky n) := (prism w X).symm (G.val τ)
  have polar (τ X) (hX : Fiber e a τ X)
      (B : Matrix n n ℚ) (b : Shows (graph τ X) (B.map (algebraMap ℚ ℂ))) :
      Polar X w (β.map τ) B := by
    have p := (hG _ _ hX).paint
    have sb : Shows (prism w X ((prism w X).symm (G.val τ))) (β.map τ) := by
      rw [OrderIso.apply_symm_apply]
      exact hβ τ
    exact ⟨p.form b, fun _ hx _ hy ↦ p.compare b X.P (lamp w) _ sb hx hy⟩
  refine ⟨S,β,?_,?_⟩
  · intro τ X hX
    obtain ⟨B,b⟩ := exists_shows (hG _ _ hX).paint.defined
    exact ⟨hS _ _ hX, B, polar _ _ hX B b⟩
  · intro σ U s
    have big : Big U := not_isMeagre_of_isOpen s.opn s.conn.nonempty
    obtain ⟨L,v⟩ := s.clear h G (w := w)
      (big.mono (fun t ht ↦ ⟨ht,hG _ _ (s.fiber t ht)⟩))
    obtain ⟨t,ht⟩ := s.conn.nonempty
    obtain ⟨B,b⟩ := exists_shows ((v t ht).2.paint.defined)
    rw [(v t ht).1] at b
    refine ⟨B,fun z hz X hX ep ↦ polar _ _ hX _ ?_⟩
    have eq : prism w X = prism w (s.X z) := by rw [prism,prism,ep]
    unfold graph
    rwa [ eq, (v z hz).1]

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization
