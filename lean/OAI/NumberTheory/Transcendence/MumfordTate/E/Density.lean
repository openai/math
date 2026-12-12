module

public import OAI.NumberTheory.Transcendence.Compiler.Samples
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Clouds
public import OAI.NumberTheory.Transcendence.Torsion.Realize
public import OAI.NumberTheory.Transcendence.Torsion.WTor

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E.Density
open L Arith Matrix Groups


variable {T : Type} [Fintype T] [DecidableEq T]
variable (ρ : GQ →* GL T ZHat) (H : Subgroup GQ) (W : Summand T)

/-- A stable set of labels in W at some finite level. -/
structure Family (Δ : Set (T → QZ)) : Prop where
  level : ∃ m : ℕ, 0 < m ∧ ∀ x ∈ Δ, m • x = 0
  mem : ∀ x ∈ Δ, x ∈ W.tor
  act : ∀ g ∈ H, ∀ x ∈ Δ, mv (ρ g).val x ∈ Δ

def Net (Δ : Set (T → QZ)) (δ : ℝ) : Prop :=
  ∀ x ∈ W.tor, ∃ d : T → ℚ, ‖d‖ ≤ δ ∧ x + QZ.mk ∘ d ∈ Δ

def LocalLevel (m : ℕ) : Prop :=
  ∀ g ∈ H, ∀ x ∈ W.tor, m • x = 0 → mv (ρ g).val x ∈ W.tor

def Local (p : Nat.Primes) : Prop :=
  ∀ k : ℕ, LocalLevel ρ H W (p.val ^ k)

def Stable : Prop :=
  ∀ g ∈ H, ∀ x ∈ W.over ZHat, (ρ g).val *ᵥ x ∈ W.over ZHat

variable {ρ H W} {Δ : Set (T → QZ)}

lemma LocalLevel.net {m : ℕ} {δ : ℝ} (h : LocalLevel ρ H W m) (hm : 0 < m)
    (hmδ : (W.cost : ℝ) / m ≤ δ) : ∃ Δ, Family ρ H W Δ ∧ Net W Δ δ := by
  refine ⟨{x | x ∈ W.tor ∧ m • x = 0}, ⟨⟨m, hm, fun _ h => h.2⟩, fun _ h => h.1,
    fun g hg x hx => ⟨h g hg x hx.1 hx.2, by rw [← mv_nsmul, hx.2, mv_zero]⟩⟩, ?_⟩
  intro x hx
  obtain ⟨d, hd, hd', hd''⟩ := W.net hx hm
  refine ⟨-d, (norm_neg _).trans_le (hd'.trans hmδ), ?_⟩
  rw [show QZ.mk ∘ (-d) = -(QZ.mk ∘ d) from funext fun _ => map_neg _ _, ← sub_eq_add_neg]
  exact ⟨W.tor.sub_mem hx (Summand.Mem.map hd QZ.mk), hd''⟩

lemma stable_of_local (h : ∀ p, Local ρ H W p) : Stable ρ H W := by
  intro g hg x hx
  rw [W.mem_over, Summand.Mem]
  funext i p
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  rw [← ZHat.mod_prime_pow, ← ZHat.mod_prime_pow]
  let m := p.val ^ k
  let : NeZero m := ⟨pow_ne_zero _ p.property.ne_zero⟩
  let f := ZHat.mod m
  have hm : (ρ g).val.map f *ᵥ (f ∘ x) ∈ W.over (ZMod m) := by
    rw [← W.mem_tor_ofZMod, ← mv_ofZMod]
    exact h p k g hg _ ((W.mem_tor_ofZMod _).mpr (W.map_mem_over f hx)) (QZ.nsmul_ofZMod_vec _)
  have ee : f.toAddMonoidHom ∘ ((ρ g).val *ᵥ x) = _ := funext (f.map_mulVec _ _)
  rw [← ee, W.mem_over, Summand.Mem, ← mv_intCast_map f.toAddMonoidHom] at hm
  exact congrFun hm i

lemma Stable.dual (h : Stable ρ H W) : Stable (glDual.comp ρ) H W.dual := by
  intro g hg x hx
  rw [W.dual.mem_over_dual, W.dual_dual, MonoidHom.comp_apply, glDual_val, ← map_inv]
  intro y hy
  rw [dotProduct_comm, transpose_mulVec_dotProduct]
  exact (W.mem_over_dual _).mp (h _ (H.inv_mem hg) y hy) x hx

lemma Stable.matStable (h : Stable ρ H W) (p : Nat.Primes) (g : GQ) (hg : g ∈ H) :
    ∀ x ∈ W.over ℂ, (realize ρ p g).val *ᵥ x ∈ W.over ℂ := by
  rw [realize_val]
  change W.over ℂ ≤ (W.over ℂ).comap ((ρ g).val.map (ZHat.std p)).mulVecLin
  refine W.over_le_of (ZHat.std p) (fun x hx => ?_)
  rw [Submodule.mem_comap, mulVecLin_apply]
  have hmul : ZHat.std p ∘ ((ρ g).val *ᵥ x) = _ := funext ((ZHat.std p).map_mulVec _ _)
  rw [← hmul]
  exact W.map_mem_over (ZHat.std p) (h g hg x hx)

/-! ### Finding an escaping label -/

-- Abbreviations for action and transverse coordinate
abbrev act (ρ : GQ →* GL T ZHat) (g : GQ) : (T → QZ) →+ (T → QZ) :=
  mvAdd (ρ g).val

abbrev out (W : Summand T) : (T → QZ) →+ (T → QZ) :=
  mvAdd W.rest.proj

lemma mul_act (ρ : GQ →* GL T ZHat) (g h : GQ) (x : T → QZ) :
    act ρ (g * h) x = act ρ g (act ρ h x) := by
  simp [act, mul_mv]

lemma tor_iff (W : Summand T) (x : T → QZ) :
    x ∈ W.tor ↔ out W x = 0 :=
  W.mem_iff_rest_proj

lemma divide_label {x : T → QZ} (hx : x ∈ W.tor) {n : ℕ} (hn : n ≠ 0) :
    ∃ y ∈ W.tor, n • y = x := by
  obtain ⟨z, hz, rfl⟩ := (W.mem_tor_iff_lift x).mp hx
  refine ⟨_, Summand.Mem.map ((W.over ℚ).smul_mem (n:ℚ)⁻¹ hz) QZ.mk, ?_⟩
  ext i
  simp [← map_nsmul, nsmul_eq_mul, mul_inv_cancel_left₀ (Nat.cast_ne_zero (R := ℚ) |>.mpr hn)]

lemma escape {m : ℕ} (h : LocalLevel ρ H W m) {p : Nat.Primes}
    (hp : ¬LocalLevel ρ H W (m * p.val)) (n : ℕ) {k} (hk : k = p.val ^ (n+1)) :
    ∃ g ∈ H, ∃ v ∈ W.tor, m • (k • v) = 0 ∧ addOrderOf (out W (act ρ g v)) = k := by
  unfold LocalLevel at hp
  push Not at hp
  obtain ⟨g, hg, x, hx, hm, hx'⟩ := hp
  obtain ⟨v, hv, rfl⟩ := divide_label hx (pow_ne_zero n p.property.ne_zero)
  subst k
  rw [mul_smul, ← mul_smul p.val, ← pow_succ'] at hm
  refine ⟨g, hg, v, hv, hm, addOrderOf_eq_prime_pow ?_ ?_⟩
  · rw [← map_nsmul, ← map_nsmul, ← tor_iff]
    exact hx'
  · rw [← map_nsmul, ← map_nsmul, ← tor_iff]
    exact h g hg _ (nsmul_mem hv _) hm

/-! ### A positive proportion of returns -/

open MeasureTheory
open scoped Arith.Often

lemma _root_.OAI.NumberTheory.Transcendence.Arith.Often.pigeonhole_of_cover
    {δ : ℝ} {P : GQ → Prop} (h : Often δ P)
    {X I : Type*} {f : GQ → X} (hf : IsLocallyConstant f)
    [Fintype I] [Nonempty I] (c : I → X) (hc : ∀ g, P g → f g ∈ Set.range c) :
    ∃ x, Often (δ / Fintype.card I) (fun g => P g ∧ f g = x) := by
  obtain ⟨s, hs, hδ, hP⟩ := h
  let u (i : I) := s ∩ f ⁻¹' {c i}
  have hu : s ⊆ ⋃ i, u i := fun g hg =>
    let ⟨i, hi⟩ := hc g (hP g hg)
    Set.mem_iUnion.mpr ⟨i, hg, hi.symm⟩
  have hsum : ∑ _i : I, δ / Fintype.card I ≤ ∑ i, haarGQ.real (u i) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
    exact hδ.trans ((measureReal_mono hu).trans (measureReal_iUnion_fintype_le u))
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨_, u i, hs.inter (hf.isClopen_fiber (c i)), hi,
    fun _ hg => ⟨hP _ hg.1, hg.2⟩⟩

lemma index_pos (h : IsOpen (H : Set GQ)) : 0 < H.index := by
  obtain ⟨K, _, rfl⟩ := exists_GK_eq H h
  rw [index_GK]
  exact Module.finrank_pos

lemma loc_act (hc : Continuous ρ) (z : T → QZ) :
    IsLocallyConstant (fun g => act ρ g z) := by
  obtain ⟨n, hn, hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (QZ.torsion_vec z)
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨x, rfl⟩ := QZ.exists_ofZMod_vec hz
  have h : Continuous fun g => (ρ g).val.map (ZHat.mod n) :=
    (ZHat.continuous_gl_iff.mp hc).matrix_map (ZHat.continuous_mod n)
  simp only [act, mvAdd_apply, mv_ofZMod]
  exact ((IsLocallyConstant.iff_continuous _).mpr h).comp
    (fun A => QZ.ofZMod n ∘ (A *ᵥ x))

def returnCost (b D k : ℕ) := D * ((k ^ b) * (k ^ b))

lemma returns {m k : ℕ} [NeZero k] (hc : Continuous ρ)
    (hH : IsOpen (H : Set GQ)) {D : ℕ} (hD : H.index ≤ D)
    (h : LocalLevel ρ H W m) {g : GQ} (hg : g ∈ H) {v : T → QZ}
    (hv : v ∈ W.tor) (hvm : m • (k • v) = 0) :
    Often (1 / returnCost (Fintype.card T) D k)
      (fun σ => σ ∈ H ∧ act ρ σ (act ρ g v) ∈ W.tor) := by
  let z := act ρ g v
  -- Two small invariants for orbit points; invariant under adding W[m].
  let f (x : T → QZ) := (m • x, out W x)
  let c (i : (T → ZMod k) × (T → ZMod k)) :=
    (QZ.ofZMod k ∘ i.1, QZ.ofZMod k ∘ i.2)
  have hrange (σ) (hσ : σ ∈ H) : f (act ρ σ z) ∈ Set.range c := by
    unfold z
    rw [← mul_act]
    have a : k • (m • act ρ (σ * g) v) = 0 := by
      rw [smul_comm, ← map_nsmul, ← map_nsmul, hvm, map_zero]
    have b : k • out W (act ρ (σ * g) v) = 0 := by
      rw [← map_nsmul, ← map_nsmul, ← tor_iff]
      exact h _ (H.mul_mem hσ hg) _ (nsmul_mem hv _) hvm
    obtain ⟨i, hi⟩ := QZ.exists_ofZMod_vec a
    obtain ⟨j, hj⟩ := QZ.exists_ofZMod_vec b
    exact ⟨(i, j), Prod.ext hi hj⟩
  obtain ⟨x, hx⟩ := (Often.subgroup H hH).pigeonhole_of_cover ((loc_act hc z).comp f) c hrange
  have hi := index_pos hH
  obtain ⟨τ, hτ, rfl⟩ := hx.exists_of_pos (by positivity)
  -- Translate the heavy fiber to a fiber giving returns.
  refine (hx.comp_mul_left (τ * g)).mono ?_ ?_
  · simp only [returnCost, Nat.cast_mul, Fintype.card_prod, Fintype.card_fun, ZMod.card,
      one_mul, div_eq_mul_inv, mul_inv]
    gcongr
  · rintro σ ⟨hs, he⟩
    have ht := H.mul_mem hτ hg
    refine ⟨(H.mul_mem_cancel_left ht).mp hs, ?_⟩
    let y := act ρ (τ * g * σ) z - act ρ τ z
    have hy : y ∈ W.tor := by
      rw [tor_iff, map_sub, sub_eq_zero]
      exact congrArg Prod.snd he
    have hym : m • y = 0 := by
      rw [smul_sub, sub_eq_zero]
      exact congrArg Prod.fst he
    have hh : act ρ (τ * g)⁻¹ y ∈ W.tor := h _ (H.inv_mem ht) y hy hym
    unfold y at hh
    rw [map_sub, ← mul_act, inv_mul_cancel_left] at hh
    unfold z at hh
    rw [← mul_act _ τ, ← mul_act _ _ (τ * g), inv_mul_cancel] at hh
    simpa [act] using W.tor.add_mem hh hv

/-! ### Offsets for the k-grid -/

variable {k : ℕ}

lemma offsets [NeZero k] {z : T → QZ} (h : addOrderOf (out W z) = k) :
    ∃ (J : Type) (_ : Fintype J) (c : J → T → QZ),
      k * Fintype.card J = k ^ W.rest.s.card ∧
      ∀ x : T → QZ, k • x = 0 → ∃ j s, x - c j - (s : ℤ) • z ∈ W.tor := by
  let D : AddSubgroup (T → QZ) :=
    W.rest.tor.toAddSubgroup ⊓ (nsmulAddMonoidHom k).ker
  have hD : Nat.card D = k ^ W.rest.s.card := W.rest.card_tor k
  have : Finite D := Nat.finite_of_card_ne_zero (by rw [hD]; exact pow_ne_zero _ (NeZero.ne k))
  let y : D := ⟨out W z, W.rest.mem_proj _, show k • out W z = 0 from
    h ▸ addOrderOf_nsmul_eq_zero (out W z)⟩
  let B := AddSubgroup.zmultiples y
  have hB : Nat.card B = k :=
    (Nat.card_zmultiples y).trans ((AddSubgroup.addOrderOf_coe y).symm.trans h)
  let := Fintype.ofFinite (D ⧸ B)
  refine ⟨D ⧸ B, Fintype.ofFinite _, fun j => j.out.val, ?_, ?_⟩
  · rw [← Nat.card_eq_fintype_card, ← hD]
    exact (congrArg (· * B.index) hB.symm).trans B.card_mul_index
  intro x hx
  let v : D := ⟨out W x, W.rest.mem_proj _, show k • out W x = 0 by rw [← map_nsmul, hx, map_zero]⟩
  let j : D ⧸ B := v
  have hv : -j.out + v ∈ B := QuotientAddGroup.eq.mp j.out_eq
  obtain ⟨s, hs⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
  have hj : out W j.out.val = j.out.val := j.out.property.1
  refine ⟨j, s, ?_⟩
  rw [tor_iff, map_sub, sub_eq_zero, map_sub, map_zsmul, hj, sub_eq_neg_add]
  exact congrArg Subtype.val hs.symm

/-! ### The endpoint tests -/

variable {a : ℝ} {P : GL T ℂ} {I J : Type}

lemma terminal [Fintype J] [NeZero k] (ha : (W.cost : ℝ) + 1 ≤ a)
    (hJ : k * Fintype.card J = k ^ W.rest.s.card)
    (c : J → T → QZ) {u : I → T → QZ} (hu : ∀ i, ∃ j, u i - c j ∈ W.tor) :
    Terminal P a k k u (0 : Matrix T T ℂ) := by
  choose j hj using hu
  choose d hd hL using fun i => W.lift k (hj i)
  refine ⟨fun i => d i + pick k ∘ c (j i), ?_, ?_⟩
  · intro i t
    have h := ((hL i t).add (isLift_pick k (c (j i) t))).mono ha
    rwa [Pi.sub_apply, sub_add_cancel] at h
  intro x
  have hk := NeZero.pos k
  have ha1 : 1 ≤ a := (le_add_of_nonneg_left (by positivity)).trans ha
  apply Compiler.Samples.Thin.mono _ hk zero_lt_one ha1
  refine ⟨W.s.card, W.s.card_le_univ, Compiler.Samples.covered_of_submodules
    (fun _ => W.over ℂ) (fun j t => (pick k (c j t) : ℂ)) (fun _ => W.finrank_over.le) ?_ ?_⟩
  · rw [inv_one, ← Nat.cast_sub W.s.card_le_univ, ← Finset.card_compl,
      Real.rpow_sub (by positivity), Real.rpow_one, Real.rpow_natCast,
      le_div_iff₀' (by positivity)]
    exact_mod_cast hJ.le
  · intro i
    refine ⟨j i, ?_⟩
    convert W.map_mem_over (Rat.castHom ℂ) (hd i) using 1
    ext
    simp [samplePt]

lemma good [NeZero k] (ha : 1 ≤ a) (d : (T → ZMod k) → T → ℚ)
    (hd : ∀ i, ‖d i‖ ≤ 1 / k) :
    ∃ h, Good P a k k (fun i => QZ.ofZMod k ∘ i + QZ.mk ∘ d i) 0 h := by
  let R := QZ.rep ∘ QZ.ofZMod k
  have hinj : Function.Injective (fun j => (R j : ℂ)) := by
    intro i j hij
    have he := congrArg QZ.mk (Rat.cast_injective hij)
    simpa only [R, Function.comp_apply, QZ.mk_rep, QZ.ofZMod_inj] using he
  obtain ⟨h, hh⟩ := Grid.exists_uniform_tame (fun _ : T => hinj)
  have hk := NeZero.pos k
  have hr := Compiler.Samples.resolves_grid hh (d := k-1) (by rw [ZMod.card]; omega)
  refine ⟨_, fun i => R ∘ i, fun _ => 0, ?_, fun _ => ?_,
    (by simp only [samplePt, mulVec_zero, add_zero]; exact hr)⟩
  · intro i t
    have he : QZ.mk ((R ∘ i) t) = _ := QZ.mk_rep _
    constructor
    · exact (QZ.norm_rep_lt_one _).le.trans ha
    · exact fun h => (hk.ne' h).elim
    · rw [he, QZ.nsmul_ofZMod]
    · refine ⟨(R ∘ i) t + d i t, by rw [map_add, he]; rfl, ?_⟩
      rw [sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
      exact ((le_div_iff₀' (by positivity)).mp
        ((norm_le_pi_norm (d i) t).trans (hd i))).trans ha
  · rw [norm_zero]
    exact Real.exp_nonneg _

/-! ### Protocol from escape and density -/

lemma no_escape [NeZero k] (hH : IsOpen (H : Set GQ)) {C r δ : ℝ} {e : ℕ}
    (ha : (W.cost : ℝ) + 1 ≤ a) (haH : (H.index : ℝ) ≤ a)
    (hb : Arch.Bound P ρ e a C) (hk : C ≤ k) (hr : 1 ≤ r)
    (hf : Family ρ H W Δ) (hnet : Net W Δ δ)
    (hδ : δ ≤ 1 / k) (hδ' : δ ≤ Arch.radius e C k 1 r)
    {z : T → QZ} (h : addOrderOf (out W z) = k)
    (hz : Often (1/r) (fun g => g ∈ H ∧ act ρ g z ∈ W.tor)) :
    False := by
  obtain ⟨J, _, c, hJ, hoff⟩ := offsets h
  choose j s hj using fun i => hoff _ (QZ.nsmul_ofZMod_vec i)
  choose d hd hd' using fun i => hnet _ (hj i)
  have ha1 : 1 ≤ a := (le_add_of_nonneg_left (by positivity)).trans ha
  let u (i : T → ZMod k) := QZ.ofZMod k ∘ i + QZ.mk ∘ d i
  obtain ⟨t, hgood⟩ := good (P := P) ha1 d (fun i => (hd i).trans hδ)
  obtain ⟨m, hm, hm'⟩ := hf.level
  obtain ⟨l, hl⟩ := ZHat.common_level (x := Sum.elim u c) (fun _ => QZ.torsion_vec _)
  let n := m * (l:ℕ)
  have hu : n • u = 0 := by
    funext i
    have hi : (l:ℕ) • u i = 0 := hl (.inl i)
    rw [Pi.smul_apply, mul_smul, hi, smul_zero, Pi.zero_apply]
  apply hb.no_march_zero (t := 1) hk (show 0 < n from Nat.mul_pos hm l.property) hr (by simp [ZMod.card]) hu hgood
  rw [Arch.March]
  refine hz.mono le_rfl ?_
  rintro g ⟨hg, hgz⟩
  let v i := act ρ g (u i)
  let y j := act ρ g (c j)
  have hmom i : v i - y (j i) ∈ W.tor := by
    have hu' : u i - c (j i) - s i • z ∈ Δ := by
      unfold u
      rw [add_sub_right_comm, add_sub_right_comm]
      exact hd' i
    have hact : act ρ g _ ∈ W.tor := hf.mem _ (hf.act g hg _ hu')
    rw [map_sub, map_sub, map_zsmul] at hact
    simpa only [sub_add_cancel] using W.tor.add_mem hact (zsmul_mem hgz (s i))
  choose d' hd₁ hd₂ using fun i => hnet _ (hmom i)
  let u' i := v i + QZ.mk ∘ d' i
  have hu' i : u' i - y (j i) ∈ Δ := by rw [add_sub_right_comm]; exact hd₂ i
  refine ⟨Matrix.map_zero _ (map_zero _), u', ?_, ?_, ?_⟩
  · funext i
    have he := hm' _ (hu' i)
    rw [smul_sub, sub_eq_zero] at he
    have hy : (l:ℕ) • c (j i) = 0 := hl (.inr _)
    unfold n
    rw [Pi.smul_apply, mul_comm, mul_smul, he, smul_comm]
    rw [← map_nsmul, hy, map_zero, smul_zero, Pi.zero_apply]
  · intro i
    exact ⟨d' i, (add_sub_cancel_left (v i) _).symm, (hd₁ i).trans hδ',
      fun he => (NeZero.ne k he).elim⟩
  · rw [Arch.March]
    refine (Often.subgroup H hH).mono ?_ (fun τ hτ => ⟨Matrix.map_zero _ (map_zero _),
      terminal ha hJ (fun j => act ρ τ (y j)) (fun i => ⟨j i, ?_⟩)⟩)
    · rw [one_div]
      exact inv_anti₀ (by exact_mod_cast index_pos hH) haH
    · change act ρ τ _ - _ ∈ W.tor
      rw [← map_sub]
      exact hf.mem _ (hf.act τ hτ _ (hu' i))


/-! ### Choosing the parameters -/

lemma exp_bound (n : ℕ) : Real.exp n ≤ (4:ℝ) ^ n := by
  suffices Real.exp 1 ≤ (4:ℝ) by
    simpa only [← Real.exp_nat_mul, mul_one] using pow_le_pow_left₀ (Real.exp_nonneg _) this n
  have hh : Real.exp (1/2) ≤ 2 := by
    rw [← inv_inv (Real.exp _), ← Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    exact le_trans (by norm_num) (Real.add_one_le_exp _)
  rw [show (1:ℝ) = 1/2 + 1/2 by norm_num, Real.exp_add]
  exact (mul_self_le_mul_self (Real.exp_nonneg _) hh).trans (by norm_num)

def tower (h : ℕ) : ℕ → ℕ := (4 ^ ·)^[h]

lemma tower_bound (h n : ℕ) : Real.exp^[h] n ≤ (tower h n : ℝ) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    rw [tower, Function.iterate_succ_apply', Function.iterate_succ_apply',
      Nat.cast_pow, Nat.cast_ofNat]
    exact (Real.exp_le_exp.mpr ih).trans (exp_bound _)

def invRadius (e C k r : ℕ) := 4 ^ (C * (2*r)^e) * (k+1)

lemma invRadius_gt (e C k r : ℕ) : k < invRadius e C k r :=
  Nat.le_mul_of_pos_left _ (by positivity)

lemma invRadius_bound (e C k r : ℕ) :
    (1 : ℝ) / invRadius e C k r ≤ Arch.radius e C k 1 r := by
  rw [invRadius, Nat.cast_mul, ← div_div, one_div, Arch.radius, Real.exp_neg]
  push_cast
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [inv_le_inv₀ (by positivity) (by positivity)]
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_add_one_eq_two]
    using exp_bound (C * (2*r)^e)

/-- Effective sensitivity input. -/
structure Config (ρ : GQ →* GL T ZHat) (H : Subgroup GQ) (e h B D : ℕ) : Prop where
  continuous : Continuous ρ
  isOpen : IsOpen (H : Set GQ)
  index : H.index ≤ D
  bounds : Nonempty T → ∃ P, ∀ a cost, 1 ≤ a → Real.exp^[h] (2 + (B : ℝ) + a) ≤ cost →
    Arch.Bound P ρ e a cost

def localThreshold (e h B D : ℕ) (W : Summand T) (p : ℕ) :=
  let a := W.cost + 1 + D
  let C := tower h (2+B+a)
  let k := p ^ (C+1)
  invRadius e C k (returnCost (Fintype.card T) D k)

def threshold (e h B D : ℕ) (W : Summand T) := localThreshold e h B D W 2

lemma localThreshold_pos (e h B D : ℕ) (W : Summand T) (p : ℕ) :
    0 < localThreshold e h B D W p :=
  Nat.zero_le _ |>.trans_lt (invRadius_gt ..)

lemma threshold_pos (e h B D : ℕ) (W : Summand T) : 0 < threshold e h B D W :=
  localThreshold_pos ..

variable {e h B D : ℕ} (cfg : Config ρ H e h B D)
include cfg

lemma local_test (hf : Family ρ H W Δ) (p : Nat.Primes)
    (hnet : Net W Δ (1 / localThreshold e h B D W p.val)) :
    Local ρ H W p := by
  cases isEmpty_or_nonempty T
  case inl =>
    intro _ _ _ x hx _
    rwa [Subsingleton.elim (mv _ x) x]
  let a := W.cost + 1 + D
  let C := tower h (2+B+a)
  let k := p.val ^ (C+1)
  have hk : C < k := Nat.lt_succ_self C |>.trans (Nat.lt_pow_self p.property.one_lt)
  have hk0 : 0 < k := Nat.zero_le _ |>.trans_lt hk
  let : NeZero k := ⟨hk0.ne'⟩
  have ha : (W.cost : ℝ) + 1 ≤ a := by exact_mod_cast (Nat.le_add_right _ D)
  have ha1 : 1 ≤ (a:ℝ) := (le_add_of_nonneg_left (by positivity)).trans ha
  obtain ⟨P, hP⟩ := cfg.bounds ‹_›
  have hb := hP a C ha1 (by simpa using tower_bound h (2+B+a))
  intro t
  induction t with
  | zero =>
    rw [pow_zero]
    intro g hg x hx hm
    rw [one_smul] at hm
    rw [hm, mv_zero]
    exact W.tor.zero_mem
  | succ t ih =>
    rw [pow_succ]
    by_contra bad
    obtain ⟨g, hg, v, hv, hvm, horder⟩ := escape ih bad C (k := k) rfl
    have hz := returns cfg.continuous cfg.isOpen cfg.index ih hg hv hvm
    refine no_escape cfg.isOpen ha ?_ hb (Nat.cast_le.mpr hk.le) ?_ hf hnet ?_
      (invRadius_bound ..) horder hz
    · exact_mod_cast cfg.index.trans (Nat.le_add_left D (W.cost + 1))
    · apply Nat.one_le_cast.mpr
      have : 0 < D := (index_pos cfg.isOpen).trans_le cfg.index
      show 0 < _
      unfold returnCost
      positivity
    · exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (invRadius_gt ..).le)

lemma test (hf : Family ρ H W Δ) (hnet : Net W Δ (1 / threshold e h B D W)) :
    Stable ρ H W := by
  have htwo := local_test cfg hf ⟨2, Nat.prime_two⟩ hnet
  refine stable_of_local ?_
  intro p
  -- arbitrarily dense, using high levels at two
  let N := localThreshold e h B D W p.val
  have hN : 0 < N := localThreshold_pos ..
  let j := W.cost * N
  have hj : (W.cost : ℝ) / ((2^j : ℕ) : ℝ) ≤ 1 / N := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (Nat.lt_pow_self (n := j) (by decide : 1 < 2)).le
  obtain ⟨Δ', hf', hnet'⟩ := (htwo j).net (by exact pow_pos (by decide) _) hj
  exact local_test cfg hf' p hnet'

open Filter

lemma moves (hn : ¬Stable ρ H W) :
    ∀ᶠ q : ℕ in atTop, ∃ g ∈ H, ∃ x ∈ W.tor, q • x = 0 ∧ act ρ g x ∉ W.tor := by
  let N := threshold e h B D W
  have hN : 0 < N := threshold_pos ..
  filter_upwards [eventually_ge_atTop (W.cost * N)] with q hq
  have hq' : 0 < q := (Nat.mul_pos W.cost_pos hN).trans_le hq
  by_contra! he
  have hl : LocalLevel ρ H W q := he
  have hb : (W.cost : ℝ) / q ≤ 1 / N := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hq
  obtain ⟨Δ, hf, hnet⟩ := hl.net hq' hb
  exact hn (test cfg hf hnet)

end OAI.NumberTheory.Transcendence.MumfordTate.E.Density
