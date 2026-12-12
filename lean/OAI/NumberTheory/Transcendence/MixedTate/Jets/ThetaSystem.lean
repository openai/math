module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.ThetaGaussian

/-!
# Finite theta systems

Construct systems and prove basepoint-freeness in each sampling block.
Track compactness information via block balances and obtain pointwise
relations, valued in finite sets, linking modular transforms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaSpace

open Filter Topology Matrix
open scoped Matrix.Norms.Elementwise

variable {g : ℕ}

variable {N L : ℕ} {n : Type}

lemma up (hd : N ∣ L) {u : n → ℂ} (hu : Level N u) : Level L u := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨k,rfl⟩ := hd
  exact ⟨(k : ℤ) • x, by rw [iv_zsmul, Int.cast_natCast, ← hx, Nat.cast_mul, mul_comm, mul_smul]⟩

lemma level_sub {u v : n → ℂ} (hu : Level N u) (hv : Level N v) :
    Level N (u - v) := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  exact ⟨x + -y, by rw [iv_add, iv_neg, smul_sub, hx, hy, sub_eq_add_neg]⟩

lemma as_char (hN : N ≠ 0) {u : Vect g} (hu : Level N u) :
    ∃ a : TChar g, u = a.vec := by
  obtain ⟨x,hx⟩ := hu
  refine ⟨(fun i => x (.inl i) / (N : ℚ), fun i => x (.inr i) / (N : ℚ)), ?_⟩
  rw [← inv_smul_smul₀ (show (N : ℂ) ≠ 0 by exact_mod_cast hN) u, hx]
  ext i; cases i <;> simp [iv, TChar.vec, div_eq_inv_mul]

def sam (b : Sample g N) : TChar g := (0, offset b)

lemma level_sam (hN : N ≠ 0) (b : Sample g N) : Level N (sam b).vec := by
  refine ⟨Sum.elim 0 (fun i => (b i).val), ?_⟩
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  ext i
  cases i <;> simp only [Pi.smul_apply, smul_eq_mul, sam, TChar.vec, Sum.elim_inl,
    Sum.elim_inr, Pi.zero_apply, offset, iv]
  · simp
  · push_cast
    field_simp

variable [BasisBounds.{0}]

/-- All characteristics of a sufficiently high level, represented
at least modulo integral translation. -/
structure Grid (g : ℕ) [BasisBounds.{0}] where
  N : ℕ
  read : readable g N (redK g)
  L : ℕ
  level_ne : L ≠ 0
  dvd : 2 * N ∣ L
  inds : Finset (TChar g)
  samples (b : Sample g N) : sam b ∈ inds
  level (i : ↥inds) : Level L i.val.vec
  full {u : Vect g} (hu : Level L u) : ∃ i : ↥inds, ∃ w, u = i.val.vec + iv ℂ w

lemma grid_exists (s : Set (TChar g)) (hs : s.Finite) : ∃ G : Grid g, s ⊆ G.inds := by
  have : Finite s := hs
  obtain ⟨M,hM,_,hm⟩ := exists_level (fun a : s => a.val)
  obtain ⟨N,hN,hr⟩ := readable_exists g (redK_ge g)
  have : NeZero N := ⟨hN⟩
  let L := 2 * N * M
  have hL : L ≠ 0 := by unfold L; positivity
  obtain ⟨A,ha,hfull⟩ := finite_level_reps (n := Idx g) hL
  let B := A ∩ {u | Level L u}
  choose f hf using fun u : B => as_char hL u.property.2
  have : Finite B := ha.inter_of_left _
  have hS := (hs.union (Set.finite_range f)).union (Set.finite_range (sam (g := g) (N := N)))
  refine ⟨⟨N,hr,L,hL,dvd_mul_right ..,hS.toFinset,?_,?_,?_⟩, ?_⟩
  · exact fun b => hS.mem_toFinset.mpr (.inr ⟨b,rfl⟩)
  · rintro ⟨a,ha⟩
    rcases hS.mem_toFinset.mp ha with (ha|⟨u,rfl⟩)|⟨b,rfl⟩
    · exact up (dvd_mul_left _ _) (hm ⟨a,ha⟩)
    · simpa only [hf] using (show Level L u.val from u.property.2)
    · exact up ((dvd_mul_left _ _).trans (dvd_mul_right _ _)) (level_sam hN b)
  · intro u hu
    obtain ⟨v,hv,hv',w,rfl⟩ := hfull u hu
    let b : B := ⟨v,hv,hv'⟩
    exact ⟨⟨_, hS.mem_toFinset.mpr (.inl (.inr ⟨b,rfl⟩))⟩, w, congrArg (· + _) (hf b)⟩
  · exact fun _ ha => hS.mem_toFinset.mpr (.inl (.inl ha))

namespace Grid

variable (G : Grid g) {τ : Mat g}

lemma small_dvd : G.N ∣ G.L := (dvd_mul_left _ _).trans G.dvd
lemma small_ne : G.N ≠ 0 := ne_zero_of_dvd_ne_zero G.level_ne G.small_dvd
lemma even : 2 ∣ G.L := (dvd_mul_right _ _).trans G.dvd

abbrev I := ↥G.inds
abbrev V := G.I → ℂ
def χ : G.I → TChar g := Subtype.val
def val (τ : Mat g) : G.V := fun i => θ₀ i.val τ

instance : Nonempty G.I := ⟨⟨_,G.samples 0⟩⟩

def block (u : Vect g) : Set G.I := {i | Level G.N (i.val.vec - u)}

def blocks : Set (Set G.I) := G.block '' {u | Level G.L u}

lemma mem_blocks {u} (hu : Level G.L u) : G.block u ∈ G.blocks := ⟨u,hu,rfl⟩

lemma block_cover (i : G.I) : ∃ B ∈ G.blocks, i ∈ B :=
  ⟨_, G.mem_blocks (G.level i), by simpa [block] using (Level.zero (n := Idx g) (N := G.N))⟩

def wt : ℕ := 2 * G.L ^ 2

lemma wt_ne : G.wt ≠ 0 := by have := G.level_ne; unfold wt; positivity

def spectrum (v : G.V) (B : Set G.I) : Set ℂ := (fun i => v i ^ G.wt) '' B

lemma block_spectrum (τ : Mat g) {u} (hu : Level G.L u) :
    G.spectrum (G.val τ) (G.block u) = (fun v => thetaF v τ 0 ^ G.wt) '' {v | Level G.N (v-u)} := by
  ext
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_, hi, congrArg (· ^ G.wt) (thetaF_const i.val τ)⟩
  rintro ⟨v,hv,rfl⟩
  change Level G.N (v-u) at hv
  have hl : Level G.L v := by simpa using (up G.small_dvd hv).add hu
  obtain ⟨i,w,rfl⟩ := G.full hl
  refine ⟨i,?_,?_⟩
  · change Level _ _
    rw [show i.val.vec - u = (i.val.vec + iv ℂ w - u) - iv ℂ w by abel]
    exact level_sub hv (level_iv _)
  · dsimp only [wt, val]
    rw [thetaF_shift_int, mul_pow, thetaF_const,
      (G.level i).fst.dot_pow ((level_iv _).add (level_iv _)), one_mul]

lemma large (h : Reduced τ) : ∃ i, 1/4 ≤ ‖G.val τ i‖ := by
  obtain ⟨b,hb⟩ := readable.large G.read (reduced_control h) 0
  exact ⟨⟨_, G.samples b⟩, hb⟩

def GoodValues (v : G.V) : Prop := ∀ B ∈ G.blocks, ∃ i ∈ B, v i ≠ 0

lemma GoodValues.nonzero {G : Grid g} {v : G.V} (hv : G.GoodValues v) : v ≠ 0 := by
  obtain ⟨i,_,hi⟩ := hv _ (G.mem_blocks Level.zero)
  intro he; exact hi (congrFun he i)

lemma good_reduced (h : Reduced τ) : G.GoodValues (G.val τ) := by
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨b,hb⟩ := readable.large G.read (reduced_control h) (W τ *ᵥ u)
  have he : thetaF ((sam b).vec + u) τ 0 ≠ 0 := by
    rw [thetaF_shift h.siegel.1, thetaF_vec, zero_add]
    have hne : θχ (sam b) τ (W τ *ᵥ u) ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/4).trans_le hb)
    simp [hne, expi]
  have hm : thetaF ((sam b).vec + u) τ 0 ^ G.wt ∈ G.spectrum (G.val τ) (G.block u) := by
    rw [G.block_spectrum τ hu]
    exact ⟨_, by simpa using level_sam G.small_ne b, rfl⟩
  obtain ⟨i,hi,heq⟩ := hm
  refine ⟨i,hi,fun hn => pow_ne_zero G.wt he ?_⟩
  rw [← heq]
  simp [hn, G.wt_ne]

def spectra (v : G.V) : Set (Set ℂ) := G.spectrum v '' G.blocks

lemma spectrum_smul (s : ℂ) (v : G.V) (B) :
    G.spectrum (s • v) B = (s ^ G.wt * ·) '' G.spectrum v B := by
  simp [spectrum, Set.image_image, mul_pow]

/-- A pointwise relation between vectors of theta coordinates.
Their blockwise spectra coincide after rescaling. -/
def Linked (v w : G.V) : Prop := ∃ s : ℂ, s ≠ 0 ∧ G.spectra v = G.spectra (s • w)

lemma spectra_smul (s : ℂ) (v : G.V) :
    G.spectra (s • v) = (fun B => (s ^ G.wt * ·) '' B) '' G.spectra v := by
  rw [spectra, spectra, Set.image_image]
  exact Set.image_congr fun _ _ => G.spectrum_smul ..

lemma Linked.symm {G : Grid g} {v w : G.V} (h : G.Linked v w) : G.Linked w v := by
  obtain ⟨s,hs,h⟩ := h
  exact ⟨s⁻¹, inv_ne_zero hs, by rw [spectra_smul,h,← spectra_smul, inv_smul_smul₀ hs]⟩

private lemma linked_of_aff (τ z : Mat g) (s : ℂ) (hs : s ≠ 0) (f : Vect g → Vect g)
    (ho : Function.Surjective f) (hl : ∀ v, Level G.L (f v) ↔ Level G.L v)
    (hb : ∀ v u, Level G.N (f v - f u) ↔ Level G.N (v-u))
    (he : ∀ v, Level G.L v →
      thetaF v τ 0 ^ G.wt = s ^ G.wt * thetaF (f v) z 0 ^ G.wt) :
    G.Linked (G.val τ) (G.val z) := by
  have hm {u} (hu : Level G.L u) :
      G.spectrum (G.val τ) (G.block u) = G.spectrum (s • G.val z) (G.block (f u)) := by
    rw [spectrum_smul, G.block_spectrum τ hu, G.block_spectrum z ((hl _).mpr hu), Set.image_image]
    have eq {v} (hv : Level G.N (v-u)) :=
      he v (by simpa using (up G.small_dvd hv).add hu)
    ext
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨_, (hb ..).mpr hv, (eq hv).symm⟩
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨v,rfl⟩ := ho w
      exact ⟨_, (hb ..).mp hw, eq ((hb ..).mp hw)⟩
  refine ⟨s,hs,?_⟩
  ext B : 1
  constructor
  · rintro ⟨_, ⟨u,hu,rfl⟩, rfl⟩
    exact ⟨_, G.mem_blocks ((hl _).mpr hu), (hm hu).symm⟩
  · rintro ⟨_, ⟨v,hv,rfl⟩, rfl⟩
    obtain ⟨u,rfl⟩ := ho v
    exact ⟨_, G.mem_blocks ((hl _).mp hv), hm ((hl _).mp hv)⟩

lemma pow_shift (h : IsSiegel τ) {v u} (hv : Level G.L v) (hu : Level G.L u) :
    thetaF (v+u) τ 0 ^ G.wt = thetaF v τ u ^ G.wt := by
  rw [thetaF_shift h.1, zero_dotProduct, expi_zero, mul_one, zero_add, mul_pow,
    wt, hu.fst.dot_pow ((hu.snd.add hv.snd).add hv.snd), one_mul]

lemma linked_of_good (h : IsSiegel τ) {P} (hp : Good τ P) :
    G.Linked (G.val τ) (G.val (P.act τ)) := by
  obtain ⟨s,hst,he⟩ := hp G.L G.even
  have hs : s ≠ 0 := by
    intro e
    apply (P.siegel h).ht_pos.ne'
    simpa [e] using hst
  obtain ⟨_,⟨d,hd,a,ha,rfl⟩,he⟩ := he _ Level.zero.family
  have hl (n) (v) : Level n (P⁻¹.mx ℂ *ᵥ v) ↔ Level n v :=
    ⟨fun hv => by simpa [mulVec_mulVec] using hv.mx P, fun hv => hv.mx _⟩
  refine G.linked_of_aff _ _ s hs (fun v => d + P⁻¹.mx ℂ *ᵥ v) ?_ ?_ ?_ ?_
  · exact fun w => ⟨P.mx ℂ *ᵥ (w-d), by simp [mulVec_mulVec]⟩
  · intro v
    rw [← hl G.L v]
    exact ⟨fun hv => by simpa using level_sub hv hd, hd.add⟩
  · intro v u
    rw [add_sub_add_left_eq_sub, ← mulVec_sub, hl]
  · intro v hv
    rw [G.pow_shift (P.siegel h) hd (hv.mx _)]
    have hx := G.pow_shift h Level.zero hv
    rw [zero_add] at hx
    rw [hx]
    simpa [wt, mulVec_mulVec, mul_pow, ha] using
      congrArg (· ^ G.wt) (he (P⁻¹.mx ℂ *ᵥ v))

variable {G} {v w : G.V}

lemma point_match (he : G.spectra v = G.spectra w) (i : G.I) :
    ∃ j, w j ^ G.wt = v i ^ G.wt := by
  obtain ⟨B,hB,hi⟩ := G.block_cover i
  have hm : G.spectrum v B ∈ G.spectra w := he ▸ ⟨B,hB,rfl⟩
  obtain ⟨A,_,ha⟩ := hm
  obtain ⟨j,_,hj⟩ : v i ^ G.wt ∈ G.spectrum w A := ha.symm ▸ ⟨i,hi,rfl⟩
  exact ⟨j,hj⟩

lemma block_match (he : G.spectra v = G.spectra w) {B} (hB : B ∈ G.blocks) :
    ∃ A ∈ G.blocks, ∀ i ∈ A, ∃ j ∈ B, ‖w j‖ = ‖v i‖ := by
  obtain ⟨A,hA,ha⟩ : G.spectrum w B ∈ G.spectra v := he.symm ▸ ⟨B,hB,rfl⟩
  refine ⟨A,hA,fun i hi => ?_⟩
  obtain ⟨j,hj,e⟩ : v i ^ G.wt ∈ G.spectrum w B := ha ▸ ⟨i,hi,rfl⟩
  exact ⟨j,hj,(pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) G.wt_ne).mp
    (by simpa using congrArg norm e)⟩

lemma norm_match (he : G.spectra v = G.spectra w) : ‖v‖ = ‖w‖ := by
  have le {v w : G.V} (h : G.spectra v = G.spectra w) : ‖v‖ ≤ ‖w‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    obtain ⟨j,hj⟩ := point_match h i
    refine le_trans (le_of_eq ?_) (norm_le_pi_norm w j)
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) G.wt_ne).mp
      (by simpa using congrArg norm hj.symm)
  exact le_antisymm (le he) (le he.symm)

lemma GoodValues.linked (hv : G.GoodValues v) (h : G.Linked v w) : G.GoodValues w := by
  obtain ⟨s,_,he⟩ := h
  intro B hB
  obtain ⟨A,hA,ha⟩ := block_match he hB
  obtain ⟨i,hi,hne⟩ := hv A hA
  obtain ⟨j,hj,e⟩ := ha i hi
  exact ⟨j,hj,fun hn => hne (norm_eq_zero.mp (by rw [← e]; simp [hn]))⟩

def Balance (G : Grid g) (v : G.V) (δ : ℝ) : Prop :=
  ∀ B ∈ G.blocks, ∃ i ∈ B, δ * ‖v‖ ≤ ‖v i‖

lemma Balance.linked {δ} (hv : G.Balance v δ) (h : G.Linked v w) : G.Balance w δ := by
  obtain ⟨s,hs,he⟩ := h
  intro B hB
  obtain ⟨A,hA,ha⟩ := block_match he hB
  obtain ⟨i,hi,hb⟩ := hv A hA
  obtain ⟨j,hj,e⟩ := ha i hi
  rw [norm_match he, norm_smul, mul_left_comm, ← e, Pi.smul_apply, norm_smul] at hb
  exact ⟨j,hj,(le_of_mul_le_mul_left hb (norm_pos_iff.mpr hs))⟩

variable (G)

lemma good (h : IsSiegel τ) : G.GoodValues (G.val τ) := by
  obtain ⟨P,hp,hr⟩ := h.reduce
  exact (G.good_reduced hr).linked (G.linked_of_good h hp).symm

lemma val_ne (h : IsSiegel τ) : G.val τ ≠ 0 := (G.good h).nonzero

/-- Finite set of possible monomial substitutions. -/
abbrev Op := G.I → G.I × ↥(Polynomial.nthRootsFinset G.wt (1 : ℂ))

def app (L : G.Op) : G.V →L[ℂ] G.V :=
  ContinuousLinearMap.pi fun i =>
    (L i).2.val • ContinuousLinearMap.proj (L i).1

lemma app_apply (L : G.Op) (v : G.V) (i : G.I) :
    G.app L v i = (L i).2.val * v (L i).1 := rfl

variable {G}

lemma Linked.rep (h : G.Linked v w) :
    ∃ L : G.Op, ‖G.app L v‖ = ‖v‖ ∧ ∃ s : ℂ, s ≠ 0 ∧ G.app L v = s • w := by
  obtain ⟨s,hs,he⟩ := h
  have hm {x} := Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero G.wt_ne) (1 : ℂ) (x := x)
  have (i : G.I) : ∃ p : G.I × ↥(Polynomial.nthRootsFinset G.wt (1 : ℂ)),
      p.2.val * v p.1 = (s • w) i := by
    obtain ⟨j,hj⟩ := point_match he.symm i
    by_cases hz : v j = 0
    · obtain hw : (s • w) i = 0 := (pow_eq_zero_iff G.wt_ne).mp (by rw [← hj,hz,zero_pow G.wt_ne])
      exact ⟨(j,⟨1, hm.mpr (one_pow _)⟩), by rw [hw]; simp [hz]⟩
    · exact ⟨(j, ⟨_, hm.mpr (by rw [div_pow, ← hj, div_self (pow_ne_zero _ hz)])⟩),
        div_mul_cancel₀ _ hz⟩
  choose L hL using this
  have e : G.app L v = s • w := funext hL
  exact ⟨L, by rw [e]; exact (norm_match he).symm, s, hs, e⟩

variable (G)

/-- If each spectral block contributes a not-too-small coordinate, then
the lattice has a not-too-long representative in each parity class. -/
lemma parity (δ : ℝ) (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧ ∀ {τ}, Reduced τ →
    G.Balance (G.val τ) δ → ∀ e : ZVec g, ∃ w : ZVec g,
      qv (Y τ) (iv ℝ (e + (2:ℤ) • w)) ≤ C := by
  have ht (i : G.I) :
      Tendsto (fun r => redK g ^ g * charCost i.val * Real.exp (-r)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (redK g ^ g * charCost i.val)
  obtain ⟨r,hr,hr'⟩ := ((eventually_all.mpr fun i =>
    (ht i).eventually (gt_mem_nhds (by positivity : 0 < δ * (1/4)))).and (eventually_gt_atTop 0)).exists
  have hN := G.small_ne
  refine ⟨(2 * (G.N : ℝ))^2 * r, by positivity, fun {τ} h hb e => ?_⟩
  let u := (2 * (G.N : ℂ))⁻¹ • iv ℂ (Sum.elim e (0 : ZVec g))
  have he : (2 * (G.N : ℂ)) • u = iv ℂ (Sum.elim e 0) :=
    smul_inv_smul₀ (mul_ne_zero two_ne_zero (by exact_mod_cast hN)) _
  have hu : Level G.L u := up G.dvd ⟨_, by push_cast; exact he⟩
  obtain ⟨i,hi,hv⟩ := hb _ (G.mem_blocks hu)
  obtain ⟨j,hj⟩ := G.large h
  have : ∃ n, qv (Y τ) (iv ℝ n + xchar i.val) < r := by
    by_contra! hh
    have hd := (reduced_control h).decay i.val r hh
    exact (hr i).not_ge (((mul_le_mul_of_nonneg_left
      (hj.trans (norm_le_pi_norm _ _)) hδ.le).trans hv).trans hd)
  obtain ⟨n,hn⟩ := this
  obtain ⟨k,hk⟩ := (show Level G.N (i.val.vec-u) from hi)
  let w := (G.N : ℤ) • n + fstV k
  have eq : iv ℝ (e + (2:ℤ) • w) = (2 * (G.N : ℝ)) • (iv ℝ n + xchar i.val) := by
    ext j
    apply Complex.ofReal_injective
    have he' := congrFun he (.inl j)
    have hk' := congrFun hk (.inl j)
    simp [iv, xchar, TChar.vec, w, fstV] at he' hk' ⊢
    linear_combination -he' - 2 * hk'
  exact ⟨w, by rw [eq,qv_smul]; gcongr⟩

lemma height (δ : ℝ) (hδ : 0 < δ) :
    ∃ d : ℝ, ∀ {τ}, Reduced τ → G.Balance (G.val τ) δ → ht τ ≤ d := by
  obtain ⟨C,hC,h⟩ := G.parity δ hδ
  obtain ⟨d,_,hd⟩ := thick_vertical_bound (g := g) (one_div_pos.mpr hC)
  refine ⟨d,fun {τ} hr hb => hd τ hr.siegel ?_⟩
  have hp := hr.siegel.2.inv
  by_contra hn
  obtain ⟨v,hv,hs,hmin⟩ := short_of_not hp hn
  have hpos := qv_iv_pos hp hv
  have (j : Fin g) : (2 : ℤ) ∣ v j := by
    obtain ⟨w,hw⟩ := h hr hb (Pi.single j 1)
    let x := Pi.single j 1 + (2 : ℤ) • w
    have hc : ((x ⬝ᵥ v : ℤ) : ℝ)^2 < 1 := by
      rw [← iv_dot]
      exact (cauchy hr.siegel _ _).trans_lt ((mul_le_mul_of_nonneg_right hw hpos.le).trans_lt
        ((lt_div_iff₀' hC).mp hs))
    have hi : (x ⬝ᵥ v)^2 < 1 := by exact_mod_cast hc
    have hz : x ⬝ᵥ v = 0 := by nlinarith
    rw [add_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul] at hz
    exact ⟨-(w ⬝ᵥ v), by linarith⟩
  choose w hw using this
  have eq : v = (2:ℤ) • w := funext hw
  have hmin' := hmin w (fun hw => hv (by rw [eq,hw,smul_zero]))
  rw [eq, iv_zsmul,qv_smul] at hpos hmin'
  linarith

end Grid

/-! ## Finiteness of reduction choices locally -/

omit [BasisBounds.{0}] in
lemma finite_between {K L : Set (Mat g)} (hK : IsCompact K) (hk : ∀ τ ∈ K, IsSiegel τ)
    (hL : IsCompact L) (hl : ∀ τ ∈ L, IsSiegel τ) :
    {P : Gamma g | ∃ τ ∈ K, P.act τ ∈ L}.Finite := by
  obtain ⟨c,hc,hc'⟩ := qv_lower (hK.image_of_continuousOn (fun τ h =>
    (hk _ h).continuousAt_H.continuousWithinAt)) (by rintro _ ⟨τ,h,rfl⟩; exact (hk _ h).H_pos)
  obtain ⟨C,hC,hC'⟩ := compact_bound hL (fun τ h =>
    (hl _ h).continuousAt_H.norm.continuousWithinAt)
  apply Set.Finite.of_finite_image (f := fun P : Gamma g => P.val) _ Subtype.val_injective.injOn
  refine (finite_ix_bound (Real.sqrt (C/c))).subset ?_
  rintro _ ⟨P,⟨τ,ht,hp⟩,rfl⟩
  refine (norm_le_iff (Real.sqrt_nonneg _)).mpr (fun i j => ?_)
  have hu := hc' _ ⟨τ,ht,rfl⟩ (P.mx ℝ *ᵥ Pi.single j 1)
  rw [← qv_pull, ← P.H_act (hk _ ht), qv_single, one_pow, one_mul, mulVec_single_one] at hu
  have hb := hu.trans ((le_abs_self _).trans ((norm_entry_le_entrywise_sup_norm _).trans (hC' _ hp)))
  exact (norm_le_pi_norm _ i).trans (Real.le_sqrt_of_sq_le ((le_div_iff₀' hc).mpr hb))

lemma finite_reductions {K : Set (Mat g)} (hK : IsCompact K) (hk : ∀ τ ∈ K, IsSiegel τ) :
    {P : Gamma g | ∃ τ ∈ K, Reduced (P.act τ)}.Finite := by
  obtain ⟨d,_,hd⟩ := compact_orbit_height hK hk
  refine (finite_between hK hk (compact_reduced d) (fun τ h => h.1.siegel)).subset ?_
  rintro P ⟨τ,hτ,h⟩
  exact ⟨τ,hτ,h,hd τ hτ P⟩

end OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaSpace
