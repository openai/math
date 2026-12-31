module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Space
public import OAI.NumberTheory.Langlands.LabelCoeff
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.UnramWeight
import Mathlib.Topology.UrysohnsLemma

/-!
# Reading the same colour as a donor weight
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open MGL LatticeModifications Plaques

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} (l : S.Scope p)

namespace LatticeModifications.FieldSetup.Scope

variable [HaveLocale]

def readRaw (w : S.Space) : l.Weight := by
  letI := l.action
  refine ⟨mkFun _ ‖w‖ w.norm_val_le, l.geometry_OK.weight_of_C₀ _
    (map_continuous w.val) w.val.zero_at_infty' ?_ (J.Valid.co ..) ?_⟩
  · intro d v
    exact w.prop _ (S.b.inv_mem v.2.1) d
  · intro d j hj
    exact w.prop _ (S.b.inv_mem (l.insert_mem j hj)) d

lemma norm_readRaw (w : S.Space) : ‖l.readRaw w‖ = ‖w‖ :=
  le_antisymm
    (norm_le (f := (l.readRaw w).val) (norm_nonneg w) w.norm_val_le)
    ((w.norm_le (norm_nonneg (l.readRaw w))).mpr (norm_apply_le (l.readRaw w).val))

def read : S.Space →L[ℂ] l.Weight :=
  LinearMap.mkContinuous
    { toFun := l.readRaw
      map_add' := fun _ _ => Subtype.ext (bfun_ext fun _ => rfl)
      map_smul' := fun _ _ => Subtype.ext (bfun_ext fun _ => rfl) }
    1 (fun w => by rw [one_mul]; exact (l.norm_readRaw _).le)


lemma norm_read (w : S.Space) : ‖l.read w‖ = ‖w‖ := l.norm_readRaw _

lemma isometry_read : Isometry l.read :=
  AddMonoidHomClass.isometry_of_norm l.read l.norm_read

lemma read_val (w : S.Space) (d) : (l.read w).val d = w.val d := rfl

lemma read_smul_val (u : Offset S.n F) (w : S.Space) (d) :
    (l.read (u • w)).val d = (l.read w).val (l.geometry.shift d u) := rfl

lemma read_unram (w : S.Space) : l.read w ∈ l.weightsUnram := by
  rw [l.mem_weightsUnram]
  intro j hj
  exact Subtype.ext (bfun_ext fun d =>
    w.prop _ (S.b.inv_mem (l.insert_mem j hj)) d)

end LatticeModifications.FieldSetup.Scope

namespace ArithmeticShtukas.Basic

def paint (S : FieldSetup F) (B : Basic F S.n S.conductor S.b) : S.Space :=
  ⟨⟨⟨_, B.continuous⟩, B.vanish⟩, fun _ hg d => B.level d hg⟩

lemma paint_val (B : Basic F S.n S.conductor S.b) (d) : (B.paint S).val d = B.Φ d := rfl

lemma read_paint [HaveLocale] (B : Basic F S.n S.conductor S.b) :
    l.read (B.paint S) = B.weight l :=
  Subtype.ext (bfun_ext fun _ => rfl)

end ArithmeticShtukas.Basic

namespace LatticeModifications.FieldSetup.Space

open Set Filter _root_.Topology
open scoped ZeroAtInfty

/-- Colours supported in `K` (topological support when `K` is closed). -/
def focus (S : FieldSetup F) (K : Set (AutoSpace S.n F)) : Submodule ℂ S.Space :=
  ⨅ d ∈ Kᶜ, LinearMap.ker (eval S d).toLinearMap

lemma mem_focus (w : S.Space) (K) :
    w ∈ focus S K ↔ ∀ d ∉ K, w.val d = 0 := by
  rw [focus]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  rfl

lemma isClosed_focus (S : FieldSetup F) (K) : IsClosed (focus S K : Set S.Space) := by
  rw [focus]
  simp only [Submodule.coe_iInf]
  exact isClosed_iInter fun d => isClosed_iInter fun _ => (eval S d).isClosed_ker

variable {K K' : Set (AutoSpace S.n F)} {w : S.Space}

lemma focus_mono (h : K ⊆ K') : focus S K ≤ focus S K' :=
  fun w hw => (w.mem_focus K').mpr fun d hd => (w.mem_focus K).mp hw d (mt (@h d) hd)

/-- A possible focus after translation. -/
def wash (S : FieldSetup F) (K : Set (AutoSpace S.n F)) (s : Set (Offset S.n F)) :
    Set (AutoSpace S.n F) :=
  (fun x => Offset.adel x.1 • x.2) '' (s ×ˢ K)


variable {s : Set (Offset S.n F)} {u : Offset S.n F}

lemma isCompact_wash (hK : IsCompact K) (hs : IsCompact s) :
    IsCompact (wash S K s) :=
  (hs.prod hK).image ((Offset.continuous_adel.comp continuous_fst).smul continuous_snd)

lemma wash_subset (h : ∀ u ∈ s, ∀ d ∈ K, Offset.adel u • d ∈ K') :
    wash S K s ⊆ K' := by
  rintro _ ⟨_,⟨hu,hd⟩,rfl⟩
  exact h _ hu _ hd

lemma wash_mono {s'} (hK : K ⊆ K') (hs : s ⊆ s') : wash S K s ⊆ wash S K' s' :=
  image_mono (prod_mono hs hK)

lemma smul_mem_focus (hw : w ∈ focus S K) (hu : u ∈ s) :
    u • w ∈ focus S (wash S K s) :=
  (mem_focus _ _).mpr fun d hd => (w.mem_focus K).mp hw ((Offset.adel u)⁻¹ • d) fun h =>
    hd ⟨(u, _), ⟨hu,h⟩, smul_inv_smul _ _⟩

/-- Uniform approximation by colours with compact focus. No properness or compact
quotient support selection needed: use the norm level sets themselves. -/
lemma approx (w : S.Space) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, IsCompact K ∧ ∃ v ∈ focus S K, dist w v ≤ ε ∧ ‖v‖ ≤ ‖w‖ := by
  obtain ⟨f, hz, ho, b⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_Iic (a := ε/2)) (isClosed_Ici (a := ε))
    (disjoint_left.mpr fun _ hx hx' => not_le_of_gt (half_lt_self hε) (le_trans hx' hx))
  let g (z : ℂ) := f ‖z‖ • z

  have cg : Continuous g := (f.continuous.comp continuous_norm).smul continuous_id
  have zg : g 0 = 0 := smul_zero _
  let v : S.Space :=
    ⟨⟨⟨_, cg.comp (map_continuous w.val)⟩, by
      rw [← zg] -- replace target centre only
      exact (cg.tendsto 0).comp w.val.zero_at_infty'⟩,
     fun _ h d => congrArg g (w.prop _ h d)⟩
  obtain ⟨K, hK, small⟩ := mem_cocompact.mp
    (w.val.zero_at_infty' (Metric.ball_mem_nhds _ (half_pos hε)))
  refine ⟨K,hK,v,(v.mem_focus _).mpr ?_,(dist_le _ _ hε.le).mpr ?_,
    (norm_le _ (norm_nonneg w)).mpr ?_⟩
  · intro d hd
    have hv : ‖w.val d‖ < ε/2 := by
      rw [← dist_zero_right]
      exact small hd
    change f ‖w.val d‖ • w.val d = 0
    rw [show f _ = 0 from hz hv.le, zero_smul]
  · intro d
    change dist _ (f _ • w.val d) ≤ ε
    by_cases h : ε ≤ ‖w.val d‖
    · rw [show f _ = 1 from ho h, one_smul, dist_self]
      exact hε.le
    · have hs (z : ℂ) : z - f ‖z‖ • z = (1 - f ‖z‖) • z := by rw [sub_smul, one_smul]
      rw [dist_eq_norm, hs, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (b _).2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (b _).1)).trans
        (not_le.mp h).le
  · intro d
    change ‖f _ • w.val d‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (b _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (b _).2).trans (w.norm_val_le _)

end LatticeModifications.FieldSetup.Space
end OAI.NumberTheory.Langlands
