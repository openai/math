module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient
import OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaBasic

public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Cusp
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.ComplexBounds

/-!
# A jet-sampling lemma for holomorphic sections on rational Siegel slices

Consider an indexed family of such slices (e.g. an orbit by the modular group
enhanced with some discrete data). Assume only:

* the orbit is locally finite,
* a uniform denominator holds for the projector of each slice,
* each slice has an analytic parametrization in `d` variables.

A section of weight `w` is a family of holomorphic functions transforming
appropriately and satisfying a mild growth condition on semidefinite half-planes.
(Transformation is only required for `Good` elements and need not be coherent
on the index set.) We show that the rank of any linear space of such sections,
restricted to their slices, is at most `C (w+1)^d`.

The key is to control values on reduced slices by the supremum over a fixed
compact core, using the maximum principle on half-planes provided by
`cusp_descent`. Then sample jets and apply Schwarz's lemma.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel

open Matrix
open scoped Matrix.Norms.Elementwise
open Set Filter Topology Metric
variable {g d : ℕ} {ℓ : Type}

structure SliceAtlas (g d : ℕ) (ℓ : Type) where
  D : ℓ → Loc g
  uniform : ∃ k ≠ 0, ∀ l, (D l).ProjDen k
  param : ∀ l, Nonempty (Param (loc (D l)) d)
  finite : ∀ {K : Set (Mat g)}, IsCompact K → (∀ τ ∈ K, IsSiegel τ) →
    {l | (loc (D l) ∩ K).Nonempty}.Finite

namespace SliceAtlas
variable (a : SliceAtlas g d ℓ)

structure Regular (f : Mat g → ℂ) : Prop where
  analytic : ∀ τ, IsSiegel τ → AnalyticAt ℂ f τ
  growth : ∀ τ, IsSiegel τ → ∀ B, B.PosSemidef → UpGrowth (f ∘ move τ B)

structure IsSection (w : ℕ) (f : ℓ → Mat g → ℂ) : Prop where
  regular : ∀ l, Regular (f l)
  transport : ∀ l τ, τ ∈ loc (a.D l) → ∀ P, Good τ P →
    ∃ l', P.act τ ∈ loc (a.D l') ∧
      ∃ s : ℝ, 0 ≤ s ∧ ht (P.act τ) = s ^ 4 * ht τ ∧
        ‖f l τ‖ ≤ s ^ w * ‖f l' (P.act τ)‖


lemma compact_slice {K : Set (Mat g)} (hK : IsCompact K) (h : ∀ τ ∈ K, IsSiegel τ)
    (D : Loc g) : IsCompact (loc D ∩ K) := by
  have hc : ContinuousOn C K :=
    fun τ hτ => (h τ hτ).analyticAt_C.continuousAt.continuousWithinAt
  have he : loc D ∩ K = K ∩ C ⁻¹' ↑D.L :=
    Set.ext (fun τ => ⟨fun h' => ⟨h'.2,h'.1.2⟩,fun h' => ⟨⟨h τ h'.1,h'.2⟩,h'.1⟩⟩)
  rw [he]
  exact hK.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed hK.isClosed D.L.closed_of_finiteDimensional)
    inter_subset_left

section Maximum
variable [BasisBounds.{0}]

def spectrum (f : ℓ → Mat g → ℂ) (b : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ l τ, τ ∈ loc (a.D l) ∧ Reduced τ ∧ ht τ ≤ b ∧ p = (ht τ, ‖f l τ‖)}

variable {a} {w : ℕ} {f : ℓ → Mat g → ℂ}

lemma spectrum_mem (l : ℓ) (τ : Mat g) (h : τ ∈ loc (a.D l)) (hr : Reduced τ)
    {b} (hb : ht τ ≤ b) : (ht τ, ‖f l τ‖) ∈ a.spectrum f b :=
  ⟨l,τ,h,hr,hb,rfl⟩

lemma IsSection.compact_spectrum (hf : a.IsSection w f) (b : ℝ) :
    IsCompact (a.spectrum f b) := by
  let K := {τ : Mat g | Reduced τ ∧ ht τ ≤ b}
  have hK : IsCompact K := compact_reduced b

  have hs : ∀ τ ∈ K, IsSiegel τ := fun _ h => h.1.siegel
  have he : a.spectrum f b = ⋃ l ∈ {l | (loc (a.D l) ∩ K).Nonempty},
      (fun τ => (ht τ, ‖f l τ‖)) '' (loc (a.D l) ∩ K) := by
    ext p
    rw [mem_iUnion₂]
    constructor
    · rintro ⟨l,τ,h,hr,hb,rfl⟩
      exact ⟨l, ⟨τ,h,hr,hb⟩, τ,⟨h,hr,hb⟩,rfl⟩
    · rintro ⟨l,_,τ,⟨h,hr,hb⟩,rfl⟩; exact spectrum_mem l τ h hr hb
  rw [he]
  exact (a.finite hK hs).isCompact_biUnion fun l _ =>
    (compact_slice hK hs (a.D l)).image_of_continuousOn
      (continuous_ht.continuousOn.prodMk (fun τ hτ =>
        ((hf.regular l).analytic τ hτ.1.1).continuousAt.norm.continuousWithinAt))

/-- Any value on a thick point is norm-dominated at the same reduced height. -/
lemma IsSection.spectrum_thick (hf : a.IsSection w f)
    (l : ℓ) (τ : Mat g) (h : τ ∈ loc (a.D l)) (htk : Thick τ) {b} (hb : ht τ ≤ b) :
    ∃ p ∈ a.spectrum f b, ‖f l τ‖ ≤ p.2 := by
  obtain ⟨P,hP,he,hr⟩ := htk.reduce h.1
  obtain ⟨l',h',s,hs,he',hle⟩ := hf.transport l τ h P hP
  have := multiplier_one h.1 hs (he.symm.trans he')

  exact ⟨_, spectrum_mem _ _ h' hr (he.le.trans hb), by simpa [this] using hle⟩

variable (a)

lemma spectrum_descent :
    ∃ b : ℝ, ∀ {w f}, a.IsSection w f → ∀ {c}, ∀ p ∈ a.spectrum f c, b < p.1 →
      ∃ q ∈ a.spectrum f c, q.1 < p.1 ∧ p.2 ≤ q.2 := by
  obtain ⟨k,hk,hd⟩ := a.uniform
  obtain ⟨b,hb⟩ := cusp_descent g k hk
  use b
  rintro w f hf c p ⟨l,τ,h,hr,hc,rfl⟩ hgt
  obtain ⟨τ',h',hlt,B,hB,⟨z,hz,he⟩,hbdy⟩ := hb _ (hd l) τ h hr hgt
  have hbd (x : ℝ) : ∃ p ∈ a.spectrum f (ht τ'), ‖f l (move τ' B x)‖ ≤ p.2 :=
    hf.spectrum_thick _ _ (hbdy x).1 (hbdy x).2.1 (hbdy x).2.2.le
  obtain ⟨q,hq,max⟩ := (hf.compact_spectrum (ht τ')).exists_isMaxOn
    (by obtain ⟨p,hp,-⟩ := hbd 0; exact ⟨_,hp⟩) continuous_snd.continuousOn
  have hdom : ‖f l τ‖ ≤ q.2 := by
    rw [he]
    refine ((hf.regular l).growth τ' h'.1 B hB).maximum ?_ ?_ hz

    · exact fun z hz => ((hf.regular l).analytic _ (h'.1.move_up hB hz)).comp (by unfold move; fun_prop)
    · intro x; obtain ⟨p,hp,hx⟩ := hbd x; exact hx.trans (max hp)
  obtain ⟨_,_,hl,hr',hle,rfl⟩ := hq
  exact ⟨_, spectrum_mem _ _ hl hr' (hle.trans (hlt.le.trans hc)), hle.trans_lt hlt, hdom⟩

lemma spectrum_dominate :
    ∃ b : ℝ, ∀ {w f}, a.IsSection w f → ∀ l τ, τ ∈ loc (a.D l) → Reduced τ →
      ∃ p ∈ a.spectrum f b, ‖f l τ‖ ≤ p.2 := by
  obtain ⟨b,hb⟩ := a.spectrum_descent
  use b
  intro w f hf l τ h hr
  obtain ⟨p,⟨hp,hle⟩,hmin⟩ := ((hf.compact_spectrum (ht τ)).inter_right
    (isClosed_le (continuous_const (y := ‖f l τ‖)) continuous_snd)).exists_isMinOn
      ⟨_, spectrum_mem l τ h hr le_rfl, le_refl (‖f l τ‖)⟩ continuous_fst.continuousOn
  have hp' : p.1 ≤ b := by
    by_contra! hb'
    obtain ⟨q,hq,hlt,hdom⟩ := hb hf p hp hb'
    exact (show p.1 ≤ q.1 from hmin ⟨hq,le_trans hle hdom⟩).not_gt hlt
  obtain ⟨_,_,hl,hr',-,rfl⟩ := hp
  exact ⟨_,spectrum_mem _ _ hl hr' hp',hle⟩

theorem spectrum_maximum :
    ∃ K : Set (Mat g), IsCompact K ∧ (∀ τ ∈ K, IsSiegel τ) ∧
      ∀ {w f}, a.IsSection w f → (∃ l τ, τ ∈ loc (a.D l) ∧ f l τ ≠ 0) →
      ∃ l, ∃ τ ∈ loc (a.D l) ∩ K, 0 < ‖f l τ‖ ∧
        ∀ l' τ', τ' ∈ loc (a.D l') → Reduced τ' → ‖f l' τ'‖ ≤ ‖f l τ‖ := by
  obtain ⟨b,hb⟩ := a.spectrum_dominate
  refine ⟨_, compact_reduced b, fun _ h => h.1.siegel, ?_⟩
  rintro w f hf ⟨l,τ,h,hne⟩
  obtain ⟨P,hP,hr⟩ := h.1.reduce
  obtain ⟨l',h',s,hs,-,hle⟩ := hf.transport l τ h P hP
  have hpos := pos_of_mul_pos_right ((norm_pos_iff.mpr hne).trans_le hle) (pow_nonneg hs w)
  obtain ⟨p,hp,hle'⟩ := hb hf _ _ h' hr
  obtain ⟨q,⟨k,z,hk,hz,hb',rfl⟩,hmax⟩ :=
    (hf.compact_spectrum b).exists_isMaxOn ⟨_,hp⟩ continuous_snd.continuousOn
  refine ⟨k,z,⟨hk,hz,hb'⟩, (hpos.trans_le hle').trans_le (hmax hp), ?_⟩
  intro k' z' hk' hz'
  obtain ⟨_,hp',hle''⟩ := hb hf _ _ hk' hz'
  exact hle''.trans (hmax hp')

end Maximum

structure Disk where
  label : ℓ
  R : ℝ
  pos : 0 < R
  map : (Fin d → ℂ) → Mat g
  analytic : AnalyticOnNhd ℂ map (closedBall 0 R)
  mem : MapsTo map (closedBall 0 R) (loc (a.D label))

def Disk.Covers {a : SliceAtlas g d ℓ} (D : a.Disk) (l : ℓ) (τ : Mat g) : Prop :=
  D.label = l ∧ τ ∈ D.map '' ball 0 (D.R / 2)


lemma cover_slice (l : ℓ) {K : Set (Mat g)} (hK : IsCompact K) (h : K ⊆ loc (a.D l)) :
    ∃ S : Set a.Disk, S.Finite ∧ ∀ τ ∈ K, ∃ D ∈ S, D.Covers l τ := by
  obtain ⟨p⟩ := a.param l
  choose R hR hb using fun x : p.U => nhds_basis_closedBall.mem_iff.mp
    (p.isOpen.mem_nhds x.property)
  obtain ⟨s,hs⟩ := (hK.image_of_continuousOn (p.continuousInv.mono h)).elim_finite_subcover
      (fun x : p.U => ball x.val (R x / 2)) (fun _ => isOpen_ball) (by
        rintro _ ⟨τ,hτ,rfl⟩
        exact mem_iUnion.mpr ⟨⟨_,(p.right τ (h hτ)).1⟩,mem_ball_self (half_pos (hR _))⟩)
  have hb' (x : p.U) {z} (hz : z ∈ closedBall 0 (R x)) : z + x.val ∈ p.U :=
    hb x (by simpa [mem_closedBall,dist_eq_norm] using hz)
  let D : p.U → a.Disk := fun x => ⟨l, R x, hR x, fun z => p.param (z + x.val),
    fun _ hz => (p.analytic _ (hb' x hz)).comp (f := fun z => z + x.val) (analyticAt_id.add analyticAt_const),
    fun _ hz => (p.left _ (hb' x hz)).1⟩

  refine ⟨_, s.finite_toSet.image D, fun τ hτ => ?_⟩
  obtain ⟨x,hx,hb''⟩ := mem_iUnion₂.mp (hs ⟨τ,hτ,rfl⟩)
  refine ⟨D x, ⟨x,hx,rfl⟩, rfl, p.inv τ - x.val, ?_, ?_⟩
  · simpa [D,mem_ball,dist_eq_norm] using hb''
  · simpa [D] using (p.right τ (h hτ)).2

lemma cover {K : Set (Mat g)} (hK : IsCompact K) (h : ∀ τ ∈ K, IsSiegel τ) :
    ∃ S : Set a.Disk, S.Finite ∧ ∀ l, ∀ τ ∈ loc (a.D l) ∩ K, ∃ D ∈ S, D.Covers l τ := by
  choose S hf hc using fun l => a.cover_slice l (compact_slice hK h (a.D l)) inter_subset_left
  refine ⟨_, (a.finite hK h).biUnion (fun l _ => hf l), fun l τ hτ => ?_⟩
  obtain ⟨D,hD,hc⟩ := hc l τ hτ
  exact ⟨D,mem_iUnion₂.mpr ⟨l,⟨τ,hτ⟩,hD⟩,hc⟩

variable [BasisBounds.{0}]

open Asymptotics in
lemma sample :
    ∃ S : Set a.Disk, S.Finite ∧ ∃ r : ℕ, ∀ {w f}, a.IsSection w f →
      (∀ D ∈ S, (f D.label ∘ D.map) =O[𝓝 0] (fun z => ‖z‖ ^ (r*w+1))) →
        ∀ l, ∀ τ ∈ loc (a.D l), f l τ = 0 := by
  obtain ⟨K,hK,hS,max⟩ := a.spectrum_maximum
  obtain ⟨S,hfin,hcover⟩ := a.cover hK hS
  let U := ⋃ D ∈ S, D.map '' closedBall 0 D.R
  have hU : IsCompact U := hfin.isCompact_biUnion fun D _ =>
    (isCompact_closedBall _ _).image_of_continuousOn D.analytic.continuousOn
  obtain ⟨c,-,hc⟩ := multiplier_bound hU (by
    intro τ hτ
    obtain ⟨D,_,z,hz,rfl⟩ := mem_iUnion₂.mp hτ
    exact (D.mem hz).1)
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt c (show (1:ℝ) < 2 by norm_num)
  refine ⟨S,hfin,r,?_⟩
  intro w f hf hv
  by_contra! hn
  obtain ⟨l,τ,hτ,hpos,hmax⟩ := max hf hn
  obtain ⟨D,hD,rfl,x,hx,rfl⟩ := hcover l τ hτ
  let M := ‖f D.label (D.map x)‖
  have hbd (z) (hz : z ∈ ball 0 D.R) : ‖(f D.label ∘ D.map) z‖ ≤ 2 ^ (r*w) * M := by
    have hz' := ball_subset_closedBall hz

    obtain ⟨P,hP,hred⟩ := (D.mem hz').1.reduce
    obtain ⟨l',h',s,hs,he,hle⟩ := hf.transport D.label _ (D.mem hz') P hP
    have hsc := hc _ (mem_iUnion₂.mpr ⟨D,hD,z,hz',rfl⟩) P s he
    rw [pow_mul]
    exact hle.trans (mul_le_mul (pow_le_pow_left₀ hs (hsc.trans hr.le) _)
      (hmax _ _ h' hred) (norm_nonneg _) (by positivity))
  have ha : AnalyticOnNhd ℂ (f D.label ∘ D.map) (ball 0 D.R) := fun z hz =>
    let hz' := ball_subset_closedBall hz
    ((hf.regular D.label).analytic _ (D.mem hz').1).comp (D.analytic _ hz')
  have hh : M ≤ M / 2 := calc
    M ≤ _ := jet_schwarz ha (hv D hD) hbd hx
    _ = M / 2 := by rw [pow_succ,div_pow,one_pow]; field_simp
  change 0 < M at hpos
  linarith

universe u

theorem dependence :
    ∃ C : ℕ, ∀ {ι : Type u} [Fintype ι] (w : ℕ) (f : ι → ℓ → Mat g → ℂ),
      (∀ c : ι → ℂ, a.IsSection w (fun l τ => ∑ i, c i * f i l τ)) →
      C * (w+1)^d < Fintype.card ι →
      ∃ c : ι → ℂ, c ≠ 0 ∧ ∀ l, ∀ τ ∈ loc (a.D l), ∑ i, c i * f i l τ = 0 := by
  classical
  obtain ⟨S,hs,r,hr⟩ := a.sample
  let := hs.fintype
  use Fintype.card S * (r+1)^d
  intro ι _ w f hf hcard
  rw [mul_assoc, ← mul_pow] at hcard
  have hcard' : Fintype.card S * (r*w+1)^d < Fintype.card ι :=
    lt_of_le_of_lt (by gcongr; nlinarith) hcard
  have hf' (i : ι) : a.IsSection w (f i) := by
    simpa using hf (fun j => if j = i then 1 else 0)
  obtain ⟨c,hne,hc⟩ := kill_jets (fun i (D : S) => f i D.val.label ∘ D.val.map)
    (fun i D =>
      have hz := mem_closedBall_self (x := (0 : Fin d → ℂ)) D.val.pos.le
      (((hf' i).regular _).analytic _ (D.val.mem hz).1).comp (D.val.analytic _ hz))
    hcard'
  exact ⟨c,hne,hr (hf c) (fun D hD => hc ⟨D,hD⟩)⟩

end SliceAtlas

namespace SliceAtlas.Regular
variable {f h : Mat g → ℂ}

lemma const (c : ℂ) : Regular (g := g) (fun _ => c) :=
  ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => UpGrowth.const c⟩

lemma add (hf : Regular f) (hh : Regular h) : Regular (fun τ => f τ + h τ) :=
  ⟨fun τ hs => (hf.analytic τ hs).add (hh.analytic τ hs),
    fun τ hs B hb => (hf.growth τ hs B hb).add (hh.growth τ hs B hb)⟩

lemma mul (hf : Regular f) (hh : Regular h) : Regular (fun τ => f τ * h τ) :=
  ⟨fun τ hs => (hf.analytic τ hs).mul (hh.analytic τ hs),
    fun τ hs B hb => (hf.growth τ hs B hb).mul (hh.growth τ hs B hb)⟩

lemma pow (hf : Regular f) (n : ℕ) : Regular (fun τ => f τ ^ n) :=
  ⟨fun τ hs => (hf.analytic τ hs).pow n,
    fun τ hs B hb => (hf.growth τ hs B hb).pow n⟩

variable {ι : Type*} [Fintype ι] {F : ι → Mat g → ℂ}

lemma sum (hf : ∀ i, Regular (F i)) : Regular (fun τ => ∑ i, F i τ) :=
  ⟨fun τ hs => Finset.analyticAt_fun_sum _ (fun i _ => (hf i).analytic τ hs),
    fun τ hs B hb => UpGrowth.sum (fun i _ => (hf i).growth τ hs B hb)⟩

lemma prod (hf : ∀ i, Regular (F i)) : Regular (fun τ => ∏ i, F i τ) :=
  ⟨fun τ hs => Finset.analyticAt_fun_prod _ (fun i _ => (hf i).analytic τ hs),
    fun τ hs B hb => UpGrowth.prod (fun i _ => (hf i).growth τ hs B hb)⟩

end SliceAtlas.Regular

abbrev Box (ι : Type*) (n : ℕ) := ι → Fin (n+1)

namespace Box
variable {ι : Type*} [Fintype ι] {n : ℕ}

def mon (e : Box ι n) (x : ι → ℂ) : ℂ := ∏ i, x i ^ (e i).val

lemma mon_mul (e : Box ι n) (x y : ι → ℂ) :
    mon e (fun i => x i * y i) = mon e x * mon e y := by
  simp only [mon, mul_pow, Finset.prod_mul_distrib]

def bihom (e : Box ι n) (x y : ι → ℂ) : ℂ :=
  ∏ i, x i ^ (e i).val * y i ^ (n - (e i).val)

lemma scale (e : Box ι n) (x y : ι → ℂ) (s : ℂ) :
    bihom e (fun i => s * x i) (fun i => s * y i) =
      s ^ (n * Fintype.card ι) * bihom e x y := by
  unfold bihom
  rw [pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_pow,mul_pow,mul_mul_mul_comm,←pow_add,Nat.add_sub_cancel' (by omega)]

lemma affine (e : Box ι n) (x y : ι → ℂ) (hy : ∀ i, y i ≠ 0) :
    bihom e x y = mon e (fun i => x i / y i) * ∏ i, y i ^ n := by
  unfold bihom mon
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [div_pow,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ (hy i)), mul_assoc,←pow_add,
    Nat.sub_add_cancel (by omega)]

variable [DecidableEq ι]

def eval (c : Box ι n → ℂ) (x : ι → ℂ) : ℂ := ∑ e, c e * mon e x

def powers (e : Box ι n) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (e i).val)

def poly (c : Box ι n → ℂ) : MvPolynomial ι ℂ :=
  ∑ e, MvPolynomial.monomial (powers e) (c e)

lemma poly_coeff (c : Box ι n → ℂ) (e : Box ι n) :
    MvPolynomial.coeff (powers e) (poly c) = c e := by
  have hi : Function.Injective (powers (ι := ι) (n := n)) := by
    intro x y h
    exact funext fun i => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)
  rw [poly, MvPolynomial.coeff_sum_apply]
  simp [hi.eq_iff]

lemma poly_ne {c : Box ι n → ℂ} (hc : c ≠ 0) : poly c ≠ 0 :=
  fun h => hc (funext fun e => by rw [← poly_coeff c e,h];simp)


lemma poly_eval (c : Box ι n → ℂ) (x : ι → ℂ) :
    MvPolynomial.eval x (poly c) = eval c x := by
  rw [poly,map_sum,eval]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
  rfl

end Box

namespace SliceAtlas
variable {ι : Type*} (a : SliceAtlas g d ℓ)

/-- `x` and `y` form tuples of sections of equal weight, with transformations that
can be chosen in common. -/
structure Balanced (t : ℕ) (x y : ℓ → Mat g → ι → ℂ) : Prop where
  left : ∀ l i, Regular (fun τ => x l τ i)
  right : ∀ l i, Regular (fun τ => y l τ i)
  transport : ∀ l τ, τ ∈ loc (a.D l) → ∀ P, Good τ P →
    ∃ l', P.act τ ∈ loc (a.D l') ∧ ∃ s : ℂ, ht (P.act τ) = ‖s‖ ^ 4 * ht τ ∧
      (∀ i, x l τ i = s ^ t * x l' (P.act τ) i) ∧
      (∀ i, y l τ i = s ^ t * y l' (P.act τ) i)

variable {a} [Fintype ι] [DecidableEq ι] {t : ℕ} {x y : ℓ → Mat g → ι → ℂ}

lemma Balanced.section_poly (h : a.Balanced t x y) {n : ℕ} (c : Box ι n → ℂ) :
    a.IsSection (t * (n * Fintype.card ι)) (fun l τ =>
      ∑ e, c e * Box.bihom e (x l τ) (y l τ)) where

  regular l := Regular.sum fun e =>
    (Regular.const _).mul (Regular.prod fun i =>
      ((h.left l i).pow _).mul ((h.right l i).pow _))
  transport l τ hτ P hP := by
    obtain ⟨l',hl',s,hs,hx,hy⟩ := h.transport l τ hτ P hP
    refine ⟨l',hl',‖s‖,norm_nonneg _,hs, le_of_eq ?_⟩
    rw [← norm_pow, ← norm_mul, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
    rw [funext hx,funext hy,Box.scale,pow_mul s,mul_left_comm]

variable [BasisBounds.{0}]

theorem Balanced.relation (h : a.Balanced t x y) (hd : d < Fintype.card ι) :
    ∃ n, ∃ c : Box ι n → ℂ, c ≠ 0 ∧ ∀ l, ∀ τ ∈ loc (a.D l), (∀ i, y l τ i ≠ 0) →
      Box.eval c (fun i => x l τ i / y l τ i) = 0 := by
  obtain ⟨C,hC⟩ := a.dependence
  let N := Fintype.card ι
  let n := C * (t * N + 1)^d
  have hlt : C * (t * (n * N) + 1)^d < Fintype.card (Box ι n) := calc
    _ ≤ C * ((t * N + 1) * (n+1)) ^ d := by gcongr; nlinarith
    _ = n * (n+1)^d := by rw [mul_pow, ←mul_assoc]
    _ < (n+1)^(d+1) := by rw [pow_succ']; gcongr; exact Nat.lt_succ_self _
    _ ≤ (n+1)^N := by gcongr; omega
    _ = _ := by simp [Box,N]

  obtain ⟨c,hne,hc⟩ := hC _ (fun e l τ => Box.bihom e (x l τ) (y l τ)) h.section_poly hlt
  refine ⟨n,c,hne,fun l τ hτ hy => ?_⟩
  apply (mul_eq_zero.mp (show Box.eval c (fun i => x l τ i / y l τ i) *
    (∏ i, y l τ i ^ n) = 0 from ?_)).resolve_right
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hy i)
  · rw [Box.eval,Finset.sum_mul]
    exact (Finset.sum_congr rfl (fun e _ => by rw [Box.affine _ _ _ hy,mul_assoc])).trans (hc l τ hτ)

end SliceAtlas

end OAI.NumberTheory.Transcendence.Exponential.Siegel
