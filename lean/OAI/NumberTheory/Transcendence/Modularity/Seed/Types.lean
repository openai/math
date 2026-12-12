module

public import OAI.NumberTheory.Transcendence.Modularity.Seed.Mild
public import OAI.NumberTheory.Transcendence.Modularity.Def.Spec
import OAI.NumberTheory.Transcendence.Modularity.Galois.FiniteChar

/-!
# Local Galois types at places away from p

* unramified
* special with residual sign
* inertia-compatible with a regular model
* scalar residual, mild and prescribed nontrivial determinant on the tame generator

The component input is `Domains`, a statement about explicit deformation
rings covering these types, stable under the needed operations.
This file also treats the gap witness for the last type.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity.Seed
open Arith Arith.Local Filter Topology IsLocalRing
open Nat (Primes)

variable {p q : Primes}

abbrev RepO (p q : Primes) := GR (GQp q) (OBar p)

def StType (a : kBar p) (s : RepO p q) : Prop :=
  ∃ b, Special s b ∧ residue _ b = a

def InType (x : GR (GQp q) ℤ_[p]) (s : RepO p q) : Prop :=
  ∀ g ∈ inertia q, s.tr g = (up x).tr g

def MixType (d : (OBar p)ˣ) (s : RepO p q) : Prop :=
  Mild s ∧ s.det (tau q) = d

structure ScalarSpot (ρ : Res p) (q : Primes) : Prop where
  ne : q ≠ p
  cast : (q.val : ZMod p) = 1
  unram : (ρ.loc q).Unram
  scalar : ∃ c : ZMod p, (ρ (FrobQ q)).val = c • (1 : M₂ (ZMod p))

class Domains : Prop where
  unram {p q : Primes} (ρ : Res p) : Def.GoodAt ρ q GR.Unram
  special {p q : Primes} (ρ : Res p) :
    q ≠ p → (a : kBar p) → Def.GoodAt ρ q (StType a)
  regular {p q : Primes} (ρ : Res p) {x : GR (GQp q) ℤ_[p]} :
    Base x → ¬Light x → red x = ρ.loc q → Def.GoodAt ρ q (InType x)
  mix {p q : Primes} {ρ : Res p} {d : (OBar p)ˣ} :
    ScalarSpot ρ q → d ≠ 1 → Def.GoodAt ρ q (MixType d)

variable {ρ : Res p} {s : RepO p q} {d : (OBar p)ˣ} {x : GR (GQp q) ℤ_[p]}

def Clean (s : RepO p q) : Prop :=
  ∀ g ∈ inertia q, s.det g = 1

lemma StType.clean {a : kBar p} (h : StType a s) : Clean s :=
  let ⟨_, hs, _⟩ := h; hs.det

lemma clean_unram (h : s.Unram) : Clean s := fun g hg ↦ Units.ext (by
  rw [GR.det_apply, h _ hg, Units.val_one, Matrix.det_one, Units.val_one])

lemma InType.clean (h : InType x s) (hx : Base x) : Clean s := fun g hg ↦ by
  rw [inert_det h hg]
  rw [up, GR.det_map, hx.det g hg, map_one]

lemma InType.refl : InType x (up x) := fun _ _ ↦ rfl

/-! ### Stability -/

def Steady (B : RepO p q → Prop) : Prop :=
  ∀ ⦃s : RepO p q⦄, B s → ∀ y χ, (∀ g ∈ inertia q, χ g = 1) →
    (∀ g, residue (OBar p) (χ g).val = 1) → B ((s.change y).twist χ)

lemma steady_unram : Steady (p := p) (q := q) GR.Unram :=
  fun _ h y _ hu _ ↦ (h.change y).twist hu

lemma steady_st (a : kBar p) : Steady (q := q) (StType a) := by
  rintro s ⟨b, hs, e⟩ y χ hu hr
  refine ⟨(χ (Frob q)).val * b, ⟨⟨?_, ?_⟩, ?_, ?_⟩, by rw [map_mul, hr, one_mul, e]⟩
  · intro g hg
    simp [hu g hg, hs.trace g hg]
  · intro g hg
    simp [hu g hg, hs.det g hg]
  · simp [hs.trace_phi]; ring
  · simp [hs.det_phi]; ring

lemma steady_in (x : GR (GQp q) ℤ_[p]) : Steady (InType x) := by
  intro s h y χ hu _ g hg
  simp [hu g hg, h g hg]

lemma steady_mix (d : (OBar p)ˣ) : Steady (q := q) (MixType d) := by
  rintro s ⟨hs, e⟩ y χ hu _
  refine ⟨fun g hg ↦ ?_, ?_⟩
  · simp [hu g hg, hs g hg]
  · simp [hu _ (tau_mem q), e]

structure Point (ρ : Res p) (B : RepO p q → Prop) (s : RepO p q) : Prop where
  continuous : Continuous s
  reduce : s.reduceBar = ρ.toBar.loc q
  good : B s

lemma Point.mix_tame (h : Point ρ (MixType d) s) (hm : ScalarSpot ρ q) : Tame s :=
  h.good.1.tame hm.ne h.continuous (by
    rw [h.reduce]
    intro g hg
    change ((ρ.loc q).map _).det g = 1
    rw [GR.det_map]
    rw [show (ρ.loc q).det g = 1 from Units.ext (by
      rw [GR.det_apply, hm.unram g hg, Units.val_one, Matrix.det_one, Units.val_one])]
    exact map_one _)

/-! ### Gap density -/

def HasGap (ρ : Res p) (B : RepO p q → Prop) : Prop :=
  ∀ c : ℝ, c < 1 → ∃ s, Point ρ B s ∧ c < ‖Def.localGap s‖

lemma HasGap.gapWitness {B : (q : Primes) → RepO p q → Prop}
    (h : HasGap ρ (B q)) : Def.GapWitness ρ B q := fun c hc ↦
  let ⟨s, hs, hl⟩ := h c hc
  ⟨s, hs.continuous, hs.reduce, hs.good, hl⟩

lemma res_zero {z : OBar p} : residue _ z = 0 ↔ ‖z‖ < 1 :=
  (residue_eq_zero_iff _).trans mem_maximalIdeal_iff_norm

lemma exists_puff (p : Primes) (m : ℕ) {c : ℝ} (hc : c < 1) :
    ∃ z : OBar p, z ≠ 0 ∧ ‖z‖ < 1 ∧ c < ‖z‖ ^ m := by
  obtain ⟨x, hx, hx'⟩ := NormedField.exists_norm_lt_one (Qpbar p)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pow_pos hx m) (max_lt hc zero_lt_one)
  have hpos : 0 < n := Nat.pos_of_ne_zero (by
    rintro rfl
    exact hn.not_ge (by rw [pow_zero]; exact pow_le_one₀ hx.le hx'.le))
  obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x hpos
  rw [norm_pow] at hx hx' hn
  have hz : z ≠ 0 := fun e ↦ hx.ne' (by rw [e, norm_zero, zero_pow hpos.ne'])
  have hz' : ‖z‖ < 1 := lt_of_not_ge fun h ↦ hx'.not_ge (one_le_pow₀ h)
  refine ⟨⟨z, hz'.le⟩, fun e ↦ hz (congrArg Subtype.val e), hz', (le_max_left c 0).trans_lt ?_⟩
  rw [pow_right_comm] at hn
  exact lt_of_pow_lt_pow_left₀ _ (pow_nonneg (norm_nonneg z) _) hn

lemma ScalarSpot.residue (h : ScalarSpot ρ q) :
    IsLocalRing.residue (OBar p) (q.val : OBar p) = 1 := by
  simpa using congrArg (algebraMap (ZMod p) (kBar p)) h.cast

lemma ScalarSpot.phi (h : ScalarSpot ρ q) :
    ∃ b : kBar p, b ≠ 0 ∧ Seed.phi (ρ.toBar.loc q) = b • (1 : M₂ (kBar p)) := by
  obtain ⟨c, hc⟩ := h.scalar
  let b := algebraMap (ZMod p) (kBar p) c
  have hb : Seed.phi (ρ.toBar.loc q) = b • (1 : M₂ (kBar p)) := by
    change (algebraMap _ _).mapMatrix (ρ (FrobQ q)).val = _
    rw [hc]
    ext
    simp [b, Matrix.one_apply, apply_ite (algebraMap (ZMod p) (kBar p))]
  refine ⟨b, fun e ↦ ?_, hb⟩
  exact (ρ.toBar.loc q (Frob q)).ne_zero (by rw [← Seed.phi, hb, e, zero_smul])

lemma ScalarSpot.unram_bar (h : ScalarSpot ρ q) : (ρ.toBar.loc q).Unram :=
  h.unram.map _

lemma unit_lift {b : kBar p} (hb : b ≠ 0) :
    ∃ u : (OBar p)ˣ, residue _ u.val = b := by
  obtain ⟨x, rfl⟩ := residue_surjective b
  have hx : IsUnit x := (isUnit_map_iff (residue _) x).mp hb.isUnit
  exact ⟨hx.unit, rfl⟩

lemma unit_norm (u : (OBar p)ˣ) : ‖u.val‖ = 1 := isUnit_iff_norm.mp u.isUnit

private lemma gap_large (r : RepO p q)
    (hq : ‖(q.val : OBar p)‖ = 1) (u : (OBar p)ˣ) (z : OBar p)
    (hz : ‖((q.val : OBar p) - 1)^2‖ < ‖z‖^2)
    (ht : r.tr (Frob q) = u.val + (1+z)*u.val)
    (hd : (r.det (Frob q)).val = u.val * ((1+z)*u.val)) :
    ‖z‖^2 ≤ ‖Def.localGap r‖ := by
  have eq :
      (q.val : OBar p) * u.val^2 * z^2 =
      (Def.localGap r + ((q.val : OBar p)-1)^2) * (r.det (Frob q)).val := by
    rw [Def.localGap, add_mul, sub_mul, mul_assoc _ _ (r.det (Frob q)).val,
      Units.inv_mul, mul_one, hd, ht]
    ring
  have n := congrArg norm eq
  rw [norm_mul, norm_mul, norm_pow, norm_pow, hq, unit_norm, one_pow, one_mul, one_mul,
    norm_mul, unit_norm, mul_one] at n
  exact (le_max_iff.mp (n.le.trans (IsUltrametricDist.norm_add_le_max _ _))).resolve_right hz.not_ge

private lemma diag_point {s : RepO p q} (hs : Point ρ (MixType d) s)
    (h : ScalarSpot ρ q) (u v : (OBar p)ˣ)
    (hu : phi (ρ.toBar.loc q) = residue _ u.val • (1 : M₂ (kBar p)))
    (hv : residue _ v.val = residue _ u.val) :
    ∃ r, Point ρ (MixType d) r ∧ r.tr (Frob q) = u.val + v.val ∧
      (r.det (Frob q)).val = u.val * v.val := by
  obtain ⟨α, hcα, eα, iα⟩ := exists_unram_OBar q u
  obtain ⟨χ, hcχ, eχ, iχ⟩ := exists_unram_OBar q (v * (s.det (Frob q))⁻¹)
  let β := χ * s.det
  have hcβ : Continuous β := hcχ.mul (GR.continuous_det hs.continuous)
  have eβ : β (Frob q) = v := by simp [β, eχ]
  have iβ g (hg : g ∈ inertia q) : β g = s.det g := by simp [β, iχ g hg]
  let m (g : GQp q) : M₂ (OBar p) := Matrix.diagonal ![(α g).val, (β g).val]
  have m₁ : m 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [m]
  have mm g g' : m (g*g') = m g * m g' := by
    simp [m, Matrix.diagonal_mul_diagonal]
  obtain ⟨r, hr⟩ := GR.exists_of_mul m m₁ mm
  have hc : Continuous r := by
    apply GR.continuous_iff_val.mpr
    simp_rw [hr]
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [m, continuous_const]
    · exact Units.continuous_val.comp hcα
    · exact Units.continuous_val.comp hcβ
  have hd g : (r.det g).val = (α g).val * (β g).val := by
    simp [GR.det_apply, hr, m, Fin.prod_univ_two]
  have ht g : r.tr g = (α g).val + (β g).val := by
    simp [GR.tr, hr, m, Fin.sum_univ_two]
  refine ⟨r, ⟨hc, ?_, fun g hg ↦ ?_, Units.ext ?_⟩, by rw [ht, eα, eβ], by rw [hd, eα, eβ]⟩
  · apply local_hom_ext (GR.continuous_reduceBar hc)
      (hs.reduce ▸ GR.continuous_reduceBar hs.continuous)
    · apply Units.ext
      rw [GR.reduceBar, GR.map_apply_val, hr, ← phi, hu]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [m, eα, eβ, hv]
    intro g hg
    have hdg : residue _ (s.det g).val = 1 := by
      change (Units.map _ _).val = 1
      rw [← GR.det_map, ← GR.reduceBar, hs.reduce, GR.det_apply, h.unram_bar g hg,
        Units.val_one, Matrix.det_one]
    apply Units.ext
    rw [GR.reduceBar, GR.map_apply_val, hr, h.unram_bar g hg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [m, iα g hg, iβ g hg, hdg]
  · simp [ht, hd, iα g hg]
  · rw [hd, iα _ (tau_mem q), iβ _ (tau_mem q), hs.good.2, Units.val_one, one_mul]

lemma mix_gap (h : ScalarSpot ρ q) (hs : Point ρ (MixType d) s) :
    HasGap (q := q) ρ (MixType d) := by
  intro c hc
  have hq : ‖(q.val : OBar p)‖ = 1 := by
    rw [← isUnit_iff_norm, ← isUnit_map_iff (residue _), h.residue]
    exact isUnit_one
  have hq' : ‖((q.val : OBar p)-1)^2‖ < 1 := by
    rw [← res_zero, map_pow, map_sub, h.residue, map_one, sub_self, zero_pow (by decide)]
  obtain ⟨z, -, hz, hz'⟩ := exists_puff p 2 (max_lt hc hq')
  obtain ⟨b, hb, e⟩ := h.phi
  obtain ⟨u, rfl⟩ := unit_lift hb
  have hv : residue (OBar p) ((1+z)*u.val) = residue _ u.val := by simp [res_zero.mpr hz]
  have hunit : IsUnit ((1+z)*u.val) :=
    (isUnit_map_iff (residue _) _).mp (hv.symm ▸ hb.isUnit)
  obtain ⟨r, hr, ht, hd⟩ := diag_point hs h u hunit.unit e hv
  rw [max_lt_iff] at hz'
  exact ⟨r, hr, hz'.1.trans_le (gap_large r hq u z hz'.2 ht hd)⟩

end OAI.NumberTheory.Transcendence.Modularity.Seed
