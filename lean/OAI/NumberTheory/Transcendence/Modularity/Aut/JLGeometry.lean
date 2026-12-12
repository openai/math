module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLLefschetz
public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLGeoSpec
public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeAPI
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CHol
import OAI.NumberTheory.Transcendence.Geo.An.IFT


@[expose] public section
noncomputable section

open UpperHalfPlane Filter Function Set
open scoped MatrixGroups Topology

namespace OAI.NumberTheory.Transcendence.Modularity.JL.Geometry

open Analytic Betti LLC

variable {m n : Lvl} {g : GLAd} (C : Hol)

lemma corr (h : Dom m n g) : Corr (K n) g (K m) :=
  ⟨K_anti h.le, h.2⟩

abbrev drop (le : m ≤ n) := C.act (Dom.one le)

include C

lemma neat (m : Lvl) : Neat Y (K m) := by
  intro y k hk e
  obtain ⟨z, a, rfl⟩ := Y.mk_surjective y
  rw [Y.smul_mk, Y.mk_eq_mk] at e
  obtain ⟨γ, h, eq⟩ := e
  have ka : k = a⁻¹ * GLQr.ad γ * a := by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq, ← eq_mul_inv_iff_mul_eq, mul_assoc]
    exact eq
  rw [ka] at hk ⊢
  rw [C.neat h.symm hk];simp

/-! ## The interior inclusion -/

omit C in
lemma induction (x : Orb Y (K m)) : ∃ a z, Orb.mk (K m) (Y.mk z a) = x := by
  obtain ⟨y, rfl⟩ := Orb.mk_surjective x
  obtain ⟨z, a, rfl⟩ := Y.mk_surjective y
  exact ⟨_, _, rfl⟩

def incl (x : Orb Y (K m)) : C.X m :=
  C.point m (induction x).choose (induction x).choose_spec.choose

lemma incl_mk (z : ℍ) (a) :
    incl C (Orb.mk (K m) (Y.mk z a)) = C.point m a z :=
  C.point_eq.mpr (Y.orb_eq.mp (induction _).choose_spec.choose_spec)

lemma inj : Injective (incl (m := m) C) := by
  intro x y
  obtain ⟨a, z, rfl⟩ := induction x
  obtain ⟨b, w, rfl⟩ := induction y
  rw [incl_mk, incl_mk, C.point_eq, Y.orb_eq]
  exact id

lemma shift (h : Dom m n g) (x : Orb Y (K n)) :
    C.act h (incl C x) = incl C (Orb.shift (corr h).2 x) := by
  obtain ⟨a, z, rfl⟩ := induction x
  rw [Orb.shift_mk, Y.smul_mk, inv_inv, incl_mk, incl_mk, C.act_point]

lemma forget (le : m ≤ n) (x : Orb Y (K n)) :
    drop C le (incl C x) = incl C (Orb.drop (K_anti le) x) := by
  obtain ⟨a, z, rfl⟩ := induction x
  rw [Orb.drop_mk, incl_mk, incl_mk, drop, C.act_point, mul_one]

/-- Use the inclusion to count any set without cusps. -/
lemma card_incl (S : Set (C.X n)) (p : Orb Y (K n) → Prop)
    (no : ∀ a, C.cusp n a ∉ S) (hp : ∀ x, incl C x ∈ S ↔ p x) :
    Nat.card S = Nat.card {x // p x} := by
  symm; apply Nat.card_congr
  refine Equiv.ofBijective (fun x => ⟨incl C x.val, (hp _).mpr x.property⟩)
    ⟨fun _ _ e => Subtype.ext (inj C (congrArg Subtype.val e)), ?_⟩
  rintro ⟨y, hy⟩
  rcases C.cover y with ⟨a, z, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨⟨_, (hp (Orb.mk (K n) (Y.mk z a))).mp (by rwa [incl_mk])⟩, Subtype.ext (incl_mk C z a)⟩
  · exact (no _ hy).elim

lemma degree_count (h : Dom m n g) (a z) :
    Nat.card (C.act h ⁻¹' {C.point m a z}) =
      (K n).relIndex (levelAt (K m) g) := by
  rw [← Orb.card_shift (corr h).2 (neat C m) (Orb.mk _ (Y.mk z a))]
  apply card_incl
  · intro b e
    exact C.point_ne_cusp _ _ _ _ ((C.act_cusp h b).symm.trans e).symm
  · intro x
    rw [mem_preimage, mem_singleton_iff, ← incl_mk, shift, (inj C).eq_iff]

lemma degree [Poincare] (h : Dom m n g) (a) :
    compactTrace ℂ (C.X n) 1 (pullH ℂ (C.act h) _ a) =
      (K n).relIndex (levelAt (K m) g) * compactTrace ℂ (C.X m) 1 a := by
  refine Lefschetz.degree_by_fibers (C.regular n) (C.dim n) (C.regular m) (C.dim m) _ _
    (fun y => ?_) a
  obtain ⟨b, z, hb⟩ : ∃ b z, Joined y (C.point m b z) := by
    rcases C.cover y with ⟨b, z, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨_, _, .refl _⟩
    · exact ⟨b, default, (C.joined_iff ..).mpr (by rw [C.vol_cusp, C.vol_point])⟩
  refine ⟨_, hb, ?_, degree_count C h b z, ?_⟩
  · apply finite_coe_iff.mp
    apply Nat.finite_of_card_ne_zero
    rw [degree_count]
    exact_mod_cast ridx_ne (K_co n) (levelAt_co (K_co m) g)
  · intro x e
    obtain ⟨_, _, rfl⟩ := C.of_act_point h e
    exact C.act_holIsoAt ..

/-! ## Ellipticity -/

omit C in
lemma elliptic (he : Ell g (K m))
    {a : GLAd} {γ : GLQr} {k} (hk : k ∈ K m)
    (e : a * g = GLQr.ad γ * a * k) :
    γ.val 1 0 ≠ 0 := by
  intro hn
  have eq : a * (g * k⁻¹) * a⁻¹ = GLQr.ad γ := by
    rw [←mul_assoc, e]; simp
  obtain ⟨q, hq⟩ := he
  apply hq k⁻¹ (inv_mem hk) (a q)
  change (a * (g * k⁻¹) * a⁻¹) q ∈ _
  rw [eq]
  apply (G2.mem_B ..).mpr
  rw [GLQr.ad_entry, hn];simp

lemma no_cusp (h : Dom m n g) (he : Ell g (K m)) (a) :
    C.act h (C.cusp n a) ≠ drop C h.le (C.cusp n a) := by
  rw [drop, C.act_cusp, C.act_cusp, mul_one]
  intro e
  obtain ⟨γ, zero, k, hk, eq⟩ := C.cusp_eq.mp e.symm
  exact elliptic he hk eq zero

lemma count_compact (h : Dom m n g) (he : Ell g (K m)) :
    Nat.card (Lefschetz.points (C.act h) (drop C h.le)) =
      Nat.card (Fix Y (K n) g (K m)) := by
  apply card_incl
  · exact no_cusp C h he
  · intro x
    rw [Lefschetz.points, mem_ofPred_eq, shift, forget, (inj C).eq_iff]
    exact (fixed_iff (corr h) x).symm

/-! ## Simplicity at fixed points -/

open MixedTate.Elliptic

omit C in
lemma hol_coe (z : ℍ) : HolIsoAt (fun w : ℍ => (w : ℂ)) z := by
  obtain ⟨e, hz, eq⟩ := chart_upper_coe z
  exact eq ▸ e.holIsoAt hz

omit C in
lemma mobius {f : GL (Fin 2) ℝ} (hf : 0 < f.val.det) (hne : f 1 0 ≠ 0) (z : ℍ) :
    HolIsoAt (fun w => ((f • w : ℍ) : ℂ) - (w : ℂ)) z := by
  let d := (f.val.det : ℂ) / (denom f z)^2
  have hd : d ≠ 1 := by
    intro eq
    obtain e := (div_eq_one_iff_eq (pow_ne_zero 2 (denom_ne_zero f z))).mp eq
    have im : (denom f z).im ≠ 0 := by simpa [denom] using mul_ne_zero hne z.im_pos.ne'
    have re := congrArg Complex.re e
    have c := congrArg Complex.im e
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at c re
    obtain h0 | h0 := mul_eq_zero.mp (show (denom f z).re * (denom f z).im = 0 by linarith)
    · rw [h0] at re
      nlinarith
    · contradiction

  let F (w : ℂ) := ((f • ofComplex w : ℍ) : ℂ) - w
  have hder : HasDerivAt F (d-1) z :=
    (hasStrictDerivAt_smul hf z).hasDerivAt.sub (hasDerivAt_id _)
  have iso : HolIsoAt F z := by
    apply HolIsoAt.of_fderiv_bijective
    · exact ((regAt_upper_iff.mp (regAt_smul_GL hf _)).comp
        (regAt_ofComplex z.im_pos)).sub regAt_id
    · rw [hder.hasFDerivAt.fderiv]
      exact mulRight_bijective₀ _ (sub_ne_zero.mpr hd)
  exact (iso.comp (hol_coe z)).congr (.of_forall fun w => by simp [F])

lemma crossing (h : Dom m n g) (he : Ell g (K m)) :
    Lefschetz.Cross 1 (C.act h) (drop C h.le) := by
  intro x hx
  rcases C.cover x with ⟨a, z, rfl⟩ | ⟨a, rfl⟩
  swap
  · exact (no_cusp C h he a hx).elim
  rw [C.act_point]
  rw [C.act_point, drop, C.act_point, mul_one] at hx
  obtain ⟨γ, fix, k, hk, eq⟩ := C.point_eq.mp hx.symm
  have hpos : 0 < (GLQr.real γ).val.det := GLQr.real_pos γ
  have hne : GLQr.real γ 1 0 ≠ 0 := by
    rw [GLQr.real_entry]
    exact_mod_cast elliptic he hk eq
  let σ : ℍ → ℍ := fun w => GLQr.real γ • w
  have hs : Tendsto σ (𝓝 z) (𝓝 z) := by
    conv_rhs => rw [fix]
    exact (regAt_smul_GL (k := .hol) hpos z).continuousAt.tendsto

  -- In the chosen charts r lifts to id, drop lifts to σ.
  have hd (w) : drop C h.le (C.point n a w) = C.point m (a * g) (σ w) := by
    rw [drop, C.act_point, mul_one]
    exact C.point_eq.mpr ⟨γ, rfl, k, hk, eq⟩
  obtain ⟨t, ht, inv, _⟩ := (C.chart m (a * g) z).exists_symm
  let L : ℂ ≃L[ℂ] Cn 1 := (ContinuousLinearEquiv.funUnique ..).symm
  have lh (w) : HolIsoAt (⇑L) w := (Chart.ofCLE L).holIsoAt trivial
  refine ⟨fun y => L ((t y : ℂ)), (lh _).comp ((hol_coe _).comp ht), ?_⟩
  apply (C.chart n a z).comp_iff.mp
  refine ((lh _).comp (mobius hpos hne z)).congr ?_
  filter_upwards [inv, hs.eventually inv] with w iw is
  change t _ = w at iw; change t _ = σ w at is
  simp only [Function.comp_apply, hd, C.act_point, iw, is, map_sub]
  rfl

/-! ## Low degree (components) -/

variable {g' : GLAd}

lemma value_act (h : Dom m n g) (a : cohom ℂ (C.X m) 0) (x) :
    value x (pullH ℂ (C.act h) 0 a) = value (C.act h x) a :=
  value_pull _ _ _

lemma low (h : Dom m n g) (h' : Dom m n g')
    (eq : angle m.val g = angle m.val g') :
    pullH ℂ (C.act h) 0 = pullH ℂ (C.act h') 0 := by
  refine LinearMap.ext fun a => value_ext fun x => ?_
  rw [value_act, value_act]
  exact value_joined a ((C.joined_iff ..).mpr (by rw [C.vol_act, C.vol_act, eq]))

lemma low_lift (h : Dom m n g) (a) :
    ∃ b, pullH ℂ (drop C h.le) 0 a = pullH ℂ (C.act h) 0 b := by
  choose rep hr using C.vol_surjective m
  let z y := rep (C.vol m y * (angle m.val g)⁻¹)
  obtain ⟨b, hb⟩ := exists_value (fun y => value (z y) a)
    (fun y y' e => by simp only [z, (C.joined_iff ..).mp e])
  refine ⟨b, value_ext fun x => ?_⟩
  rw [drop, value_act, value_act, hb]
  exact value_joined _ ((C.joined_iff ..).mpr (by simp [z, C.vol_act, hr]))

/-! ## Middle degree

Compute the adjoint correspondence via deck transformations.
-/

def operator (m : Lvl) (g : GLAd) :
    Module.End ℂ (cohom ℂ (C.X m) 1) :=
  (C.es m).symm.conj (LinearMap.piMap fun _ => (A.rep 2).cosetEnd g (K m))

lemma es_op (x : cohom ℂ (C.X m) 1) (i) :
    C.es m (operator C m g x) i = (A.rep 2).cosetEnd g (K m) (C.es m x i) := by
  rw [operator, LinearEquiv.conj_apply_apply, LinearEquiv.apply_symm_apply]
  rfl

lemma op_trace (ha : (A.rep 2).IsAdm) (m : Lvl) (g : GLAd) :
    LinearMap.trace ℂ _ (operator C m g) = 2 * (A.rep 2).cosetTrace g (K m) := by
  have := ha.finite (K m) (K_co m).isOpen
  rw [operator, LinearMap.trace_conj', two_mul, Rep.cosetTrace_def, ←LinearMap.trace_prodMap']
  exact Rep.trace_eq_of_equiv (LinearEquiv.finTwoArrow ℂ _) (fun _ => rfl)

lemma es_drop (le : m ≤ n) (x : cohom ℂ (C.X m) 1) (i) :
    (C.es n (pullH ℂ (drop C le) 1 x) i).val = (C.es m x i).val := by
  rw [drop, C.es_pull, map_one]
  rfl

abbrev deck (n : Lvl) (k : K m) :=
  C.act (Dom.k n (K_le m k.property))

lemma deck_drop (le : m ≤ n) (k : K m) (x) :
    pullH ℂ (deck C n k) 1 (pullH ℂ (drop C le) 1 x) =
      pullH ℂ (drop C le) 1 x := by
  apply (C.es n).injective
  refine funext fun i => Subtype.ext ?_
  rw [deck, C.es_pull, es_drop]
  exact (A.rep 2).mem_Fixed.mp (C.es m x i).property k k.property

lemma deck_sum (ha : (A.rep 2).IsAdm) (h : Dom m n g)
    {I : Type} [Fintype I] (s : I → K m)
    (hs : Bijective (fun i => (s i : (K m) ⧸ (K n).subgroupOf (K m))))
    (x : cohom ℂ (C.X m) 1) :
    ∑ i, pullH ℂ (deck C n (s i)) 1 (pullH ℂ (C.act h) 1 x) =
      (Fintype.card I : ℂ) • pullH ℂ (drop C h.le) 1 (operator C m g x) := by
  apply (C.es n).injective
  rw [map_sum, map_smul]
  refine funext fun j => Subtype.ext ?_
  rw [Finset.sum_apply, Submodule.coe_sum, Pi.smul_apply, Submodule.coe_smul_of_tower,
    es_drop, es_op, Rep.coe_cosetEnd, ← C.es_pull h]
  rw [← ha.smooth.sum_avg_of_bijective (K_co m).isCompact (K n) s hs
    (C.es n _ j).property]
  exact Finset.sum_congr rfl (fun _ _ => C.es_pull _ _ _)

open Lefschetz (pairing)

variable [Poincare]

lemma pairing_act (h : Dom m n g) (x y) :
    pairing (pullH ℂ (C.act h) 1 x) (pullH ℂ (C.act h) 1 y) =
      (K n).relIndex (levelAt (K m) g) * pairing x y := by
  rw [Lefschetz.pairing, LinearMap.compr₂_apply, ←pullH_cupH, degree]
  rfl

lemma pairing_deck (le : m ≤ n) (k : K m) (x y) :
    pairing (pullH ℂ (deck C n k) 1 x) (pullH ℂ (drop C le) 1 y) =
      pairing x (pullH ℂ (drop C le) 1 y) := by
  have eq : levelAt (K n) k.val = K n := by
    have norm := GLAd.Kp_normal n (K_le m k.property)
    ext a
    rw [mem_levelAt]
    exact (Subgroup.mem_normalizer_iff''.mp norm a).symm
  conv_lhs => rw [← deck_drop C le k y]
  rw [deck, pairing_act, eq, Subgroup.relIndex_self, Nat.cast_one, one_mul]

lemma pairing_transfer (ha : (A.rep 2).IsAdm) (h : Dom m n g) (x y) :
    pairing (pullH ℂ (C.act h) 1 x) (pullH ℂ (drop C h.le) 1 y) =
      (K n).relIndex (K m) * pairing (operator C m g x) y := by
  let I := (K m) ⧸ (K n).subgroupOf (K m)
  have : Finite I := finite_rcosets _ (K_co m) (K_co n)
  have : Fintype I := Fintype.ofFinite I
  let s (i : I) := Quotient.out i
  have eq := deck_sum C ha h s (by
    simp_rw [s, QuotientGroup.out_eq']
    exact bijective_id) x
  have w := congrArg (fun t => pairing t (pullH ℂ (drop C h.le) 1 y)) eq
  rw [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply] at w
  simp_rw [pairing_deck] at w
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul,
    mul_right_inj' (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := I)).ne'),
    drop, pairing_act C (Dom.one h.le), levelAt_one] at w
  exact w

/-! ## Trace comparison -/

omit C [Poincare] in
lemma abelian {M : Type} [CommMonoid M] (χ : GLAd →* M)
    (a b : GLAd) (eq : g' = a * b * a⁻¹ * b⁻¹ * g) : χ g = χ g' := by
  rw [eq, map_mul, map_mul, map_mul, map_mul,
    mul_assoc (χ a), mul_comm (χ b), ←mul_assoc,
    ←map_mul, mul_inv_cancel, map_one, one_mul, ←map_mul, mul_inv_cancel, map_one, one_mul]

lemma principal (ha : (A.rep 2).IsAdm)
    (he : Ell g (K m)) (he' : Ell g' (K m))
    (a b : GLAd) (eq : g' = a * b * a⁻¹ * b⁻¹ * g) :
    count Y g (K m) - count Y g' (K m) =
      -2 * ((A.rep 2).cosetTrace g (K m) - (A.rep 2).cosetTrace g' (K m)) := by
  obtain ⟨n, h, h'⟩ := ((eventually_dom m g).and (eventually_dom m g')).exists
  have cmp : Lefschetz.Compare (C.act h) (C.act h') (drop C h.le)
      (((K n).relIndex (K m) : ℂ) • (operator C m g - operator C m g')) := by
    refine ⟨low C h h' (abelian _ a b eq), low_lift C h, fun x => ?_, fun x y => ?_⟩
    · rw [degree, degree, shift_index_eq (K_co n) (K_co m) (corr h) (corr h') (fun χ => abelian χ a b eq)]
    · rw [pairing_transfer C ha, pairing_transfer C ha, LinearMap.smul_apply,
        LinearMap.sub_apply, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
        smul_eq_mul, mul_sub]
  rw [count_eq (K_co m) (K_co n) (neat C m) (corr h),
    count_eq (K_co m) (K_co n) (neat C m) (corr h'),
    ← sub_div, div_eq_iff (ridx_ne (K_co n) (K_co m)),
    ← count_compact C h he, ← count_compact C h' he']

  rw [cmp.count (C.regular n) (C.dim n) (C.regular m) (C.dim m) (C.finite m)
      (crossing C h he) (crossing C h' he'),
    map_smul, map_sub, smul_eq_mul, op_trace C ha, op_trace C ha]
  ring

omit C

omit [Poincare] in
lemma subell {U : Subgroup GLAd} (le : K m ≤ U) (he : Ell g U)
    {k} (hk : k ∈ U) : Ell (g * k) (K m) := by
  obtain ⟨q, h⟩ := he
  exact ⟨q, fun l hl => by
    rw [mul_assoc]
    exact h _ (U.mul_mem hk (le hl))⟩

theorem assemblyStep [Bridge] (hc : HolCurves) : GeoTrace := by
  obtain ⟨C⟩ := hc
  have ha := Bridge.adm 2
  refine ⟨neat C ⟨4, by decide, by decide⟩, ?_⟩
  intro U hu hn g g' he he' hf hf' a b eq
  obtain ⟨m, _, hle⟩ := K_basis.mem_iff.mp hu.nhds
  refine count_compare_shrink ha _ hu (K_co m) hle hn hf hf' fun k hk =>
    principal C ha (subell hle he hk) (subell hle he' hk) a b ?_
  rw [eq, mul_assoc]

end OAI.NumberTheory.Transcendence.Modularity.JL.Geometry
