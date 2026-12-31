module

public import OAI.NumberTheory.Langlands.WeightMonodromy.GoodPrimeTheorem
public import OAI.NumberTheory.Langlands.FRep.GlobalAPI
public import OAI.NumberTheory.Langlands.WDPurity
public import Mathlib.NumberTheory.NumberField.CMField
import OAI.NumberTheory.Langlands.CMFilter
import OAI.NumberTheory.Langlands.SameRoots
import OAI.NumberTheory.Langlands.WD.PureBounds
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.CommonPower
import OAI.NumberTheory.Langlands.FRep.GeomBasic

/-!
# One CM field for all places and all lifts
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Result

open FRep WeilDegree LocalWeil


open Filter _root_.NumberField

section
variable {W k : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
  [Field k] [CharZero k] [IsAlgClosed k]
  (D : WD k W) (ι : AlgClosure ℚ →+* k)

omit [IsAlgClosed k] in
private theorem finite : ((D.r.roots) '' {g | deg g = 1}).Finite := by
  let f := frob W
  refine (D.openKer.finite_inertia.image (fun A => (A * D.r.ρ f).charpoly.roots)).subset ?_
  rintro _ ⟨g,hg,rfl⟩
  change deg g = 1 at hg
  refine ⟨_,⟨g * f⁻¹,by simp [deg_mul,f,hg],rfl⟩, ?_⟩
  dsimp only
  rw [← map_mul,inv_mul_cancel_right]; rfl

private theorem maximal {w : ℤ} (pure : D.Pure w)
    (g : W) (hg : deg g = 1) :
    RootsOver ι (maximalCM _) (D.r.roots g) := by
  have n (x : k) (hx : x ∈ D.r.roots g) :
      ∃ j : ℤ, HasAllNorm x ((q W : ℝ) ^ ((j : ℝ) / 2)) := by
    obtain ⟨j,h⟩ := pure.hasNorm_r hx
    exact ⟨w-j,by simpa only [hg, Int.cast_one, one_mul, Int.cast_sub] using! h⟩
  obtain ⟨m,e⟩ := emb_multiset ι (s := D.r.roots g) (fun x hx => (n x hx).choose_spec.1)
  intro i hi
  refine ⟨m,e,(Multiset.map_congr rfl (fun x hx => hi x ?_)).trans e⟩

  obtain ⟨j,h⟩ := n (ι x) (by rw [← e]; exact Multiset.mem_map.mpr ⟨_,hx,rfl⟩)
  have t := (hasAllNorm_map_iff ι).mp h
  refine mem_maximalCM_of_norm_sq t.1 ((q W : ℚ) ^ j) (fun σ => ?_)
  rw [(t.map σ).norm, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

private theorem coeff (E : IntermediateField ℚ (AlgClosure ℚ)) (g : W) :
    RootsOver ι E (D.r.roots g) ↔
    ∀ n, ∃ x ∈ E, (D.r.charpoly g).coeff n = ι x :=
  rootsOver_iff_coeff (D.r.charpoly_monic g) (D.r.splits_charpoly g)

private theorem fixed {w : ℤ} (pure : D.Pure w) (g : W) (hg : deg g = 1) :
    ∀ᶠ E in cmFilter (AlgClosure ℚ), RootsOver ι E (D.r.roots g) := by
  have s := (coeff D ι _ _).mp (maximal D ι pure g hg)
  have f : ∀ᶠ E in cmFilter (AlgClosure ℚ), ∀ n ∈ (D.r.charpoly g).support,
      ∃ x ∈ E, (D.r.charpoly g).coeff n = ι x := by
    refine (Finset.eventually_all _).mpr (fun n _ => ?_)
    obtain ⟨x,h,e⟩ := s n
    exact (cmFilter_eventually_mem h).mono (fun _ hx => ⟨x,hx,e⟩)
  refine f.mono (fun E hf => (coeff D ι _ _).mpr (fun n => ?_))
  by_cases hn : n ∈ (D.r.charpoly g).support
  · exact hf n hn
  · exact ⟨0,E.zero_mem,by simpa using hn⟩

private theorem all_deg {w : ℤ} (pure : D.Pure w) :
    ∀ᶠ E in cmFilter (AlgClosure ℚ), ∀ g : W, deg g = 1 → RootsOver ι E (D.r.roots g) := by
  have h : ∀ᶠ E in cmFilter (AlgClosure ℚ), ∀ r ∈ D.r.roots '' {g | deg g = 1}, RootsOver ι E r := by
    apply (finite D).eventually_all.mpr
    rintro _ ⟨g,hg,rfl⟩
    exact fixed D ι pure g hg
  exact h.mono (fun _ h g hg => h _ ⟨g,hg,rfl⟩)

private theorem inside {w : ℤ} (pure : D.Pure w)
    (E : IntermediateField ℚ (AlgClosure ℚ)) (g : W) (hg : deg g = 1)
    (h : RootsOver ι E (D.r.roots g)) :
    RootsOver ι (E ⊓ maximalCM _) (D.r.roots g) := by
  have s := (coeff D ι _ _).mp (maximal D ι pure g hg)
  rw [coeff] at h ⊢
  intro n
  obtain ⟨x,b,e⟩ := s n
  obtain ⟨y,a,eq⟩ := h n
  obtain rfl := ι.injective (e.symm.trans eq)
  exact ⟨x,⟨a,b⟩,e⟩
omit [IsAlgClosed k] in
private theorem same (un : D.Unramified) (g : W) (hg : deg g = 1) :
    D.r.roots g = D.r.roots (frob W) := by
  have s : g * (frob W)⁻¹ ∈ inertia W := by simp [deg_mul,hg]
  have e : D.r.ρ g = D.r.ρ (frob W) := calc
    _ = D.r.ρ (g * (frob W)⁻¹) * D.r.ρ (frob W) := by rw [← map_mul,inv_mul_cancel_right]
    _ = _ := by rw [MonoidHom.mem_ker.mp (un.2 s),one_mul]
  exact congrArg (fun a => a.charpoly.roots) e

end

variable [PeriodRings] [LocalWDData] [LocalWDTheory]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)}

theorem field (hx : X.Geometric) (good : GoodPrimeProperties X)
    (pure : ∀ v : FinPlace F, v.p.val ≠ p → (X.wd v).Pure X.arithWeight)
    (ι : AlgClosure ℚ →+* QpBar p) :
    ∃ E : IntermediateField ℚ (AlgClosure ℚ),
      FiniteDimensional ℚ E ∧ IsGalois ℚ E ∧ IsCMField E ∧
      ∀ v : FinPlace F, v.p.val ≠ p → ∀ g, deg g = 1 →
        RootsOver ι E ((X.wd v).r.roots g) := by
  obtain ⟨w,hwt⟩ := good.weight_int
  rw [hwt] at pure
  push_cast at pure
  obtain ⟨E,hE,c⟩ := good.field ι
  let S := {v | ¬ (X.Good v ∧ RootsOver ι E (X.aFrobRoots v))}
  have fin : S.Finite := hx.eventually_good.and c
  have fix : ∀ᶠ D in cmFilter (AlgClosure ℚ), ∀ v ∈ S, v.p.val ≠ p → ∀ g, deg g = 1 →
      RootsOver ι D ((X.wd v).r.roots g) := by
    apply fin.eventually_all.mpr
    intro v _
    by_cases h : v.p.val ≠ p
    · exact (all_deg _ ι (pure v h)).mono (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ h' => (h h').elim)
  obtain ⟨D,⟨hd,gd,md⟩,le,f⟩ :=
    (cmFilter_eventually.and ((cmFilter_eventually_inf_le E).and fix)).exists
  refine ⟨D,hd,gd,md,fun v hv g hg => ?_⟩
  by_cases hs : v ∈ S
  · exact f v hs hv g hg
  unfold S at hs
  rw [Set.mem_ofPred_eq,not_not] at hs
  refine (inside _ ι (pure v hv) E g hg ?_).mono le
  rw [same _ (hx.wd_unramified hs.1) g hg,hx.wd_roots_frob hs.1]
  exact hs.2

end OAI.NumberTheory.Langlands.WeightMonodromy.Result
