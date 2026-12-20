module

public import OAI.NumberTheory.RankCircuits.LT.Base.Boxes
public import OAI.NumberTheory.RankCircuits.LT.CFT.Local.Done
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    (t : Flight K L)

lemma row_open (r) : IsOpenMap (t.NBU r) := by
  have pow : map (· ^ t.d) (𝓝 (1 : B K r)) = 𝓝 1 := by
    have f := (hasStrictFDerivAt_pow (𝕜:=Ground r) t.d (x:= (1 : B K r)))
    rw [f.map_nhds_eq_of_surj,one_pow]
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨(t.d : Ground r)⁻¹ • y,?_⟩
    change (_ • ContinuousLinearMap.id (Ground r) (B K r)) _ = _
    have nz : (t.d : Ground r) ≠ 0 := by exact_mod_cast t.prime.ne_zero
    simpa [nsmul_eq_mul, Algebra.smul_def,smul_eq_mul] using smul_inv_smul₀ nz y
  have equ : map (t.NBU r) (map (B.mapU r t.i) (𝓝 1)) = 𝓝 1 := by
    apply map_injective Units.val_injective
    rw [map_map, map_map,
      show (Units.val ∘ t.NBU r) ∘ B.mapU r t.i = (· ^ t.d) ∘ Units.val from
        funext (fun x => t.NB_i x.val), ← map_map,
      Units.isOpenEmbedding_val.map_nhds_eq, Units.val_one, pow]
  refine IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr (equ.ge.trans (map_mono ?_))
  simpa only [map_one,Tendsto] using (B.continuous_mapU r t.i).tendsto 1

lemma row_unit : ∀ᶠ r in cofinite,
    B.intU K r ≤ (B.intU L r).map (t.NBU r) := by
  have := donePost
  refine cofinite_row.mpr ((good_late L).mono fun p good x hx => ?_)
  have e : (∏ v : Spot K (some p), v.postU (v.readU x)) = x := by
    refine Units.ext (B.ext_spot fun v => ?_)
    change v.read ((Units.coeHom _) _) = _
    rw [map_prod,map_prod,Finset.prod_eq_single v]
    · exact v.read_post _
    · exact fun w _ h => Spot.read_post_of_ne h.symm _
    · simp
  rw [← e]
  refine Subgroup.prod_mem _ fun v _ => ?_
  obtain ⟨w,h⟩ := Spot.under_surjective t.i v
  obtain ⟨y,a,b⟩ := Post.unit t h good _
    (Spot.intU_iff.mp (B.intU_iff.mp hx v))
  refine ⟨w.postU (Units.mk0 y (by intro e; simp [e] at b)), B.intU_iff.mpr (fun z =>
    Spot.intU_iff.mpr ?_), Units.ext ?_⟩
  · change ‖z.read (w.post y)‖ = 1
    by_cases e : z = w
    · subst z; rw [Spot.read_post,b]
    · rw [Spot.read_post_of_ne e,norm_one]
  · exact (B.normMap_post _ h y).trans (congrArg v.post a)

lemma lift_box (U : ∀ r, Set (B L r)ˣ)
    (h : ∀ᶠ r in cofinite, U r = B.intU L r)
    (x : (Ade K)ˣ) (hit : ∀ r, Ade.getU r x ∈ t.NBU r '' U r) :
    ∃ y, (∀ r, Ade.getU r y ∈ U r) ∧ t.NAU y = x := by
  choose y o e using hit
  obtain ⟨z,hz⟩ := Ade.mkU y (h.mono fun r hr => hr.subset (o r))
  exact ⟨z,fun r => (hz r).symm ▸ o r, Ade.extU (fun r => by
    rw [← e r, ← hz]
    exact Units.ext (Ade.normMap_apply ..))⟩

lemma row_sum_open : IsOpenMap t.NAU := by
  refine IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr (le_map_iff.mpr fun V hV => ?_)
  obtain ⟨U,op,m,h,u⟩ := Ade.nhdsU.mp hV
  have im (r) : t.NBU r '' U r ∈ 𝓝 (Ade.getU r 1) := by
    simpa only [map_one] using (row_open t r).image_mem_nhds ((op r).mem_nhds (m r))
  refine mem_of_superset (Ade.ripU.box_mem im ((h.and (row_unit t)).mono
    (fun r hr => by rw [hr.1]; exact hr.2))) ?_
  intro x hx
  obtain ⟨y,hy,e⟩ := lift_box t U h x hx
  exact ⟨_,u hy,e⟩

lemma lift_raw (x : Kˣ) (h : ∀ r, ∃ y, t.NB r y = B.diag r (x : K)) :
    ∃ y, t.NAU y = Ade.diagU x := by
  let z := Ade.diagU x
  let ok (r) := Ade.getU r z ∈ (B.intU L r).map (t.NBU r)
  let U (r) : Set (B L r)ˣ := if ok r then B.intU L r else Set.univ
  refine Exists.imp (fun y h => h.2) ( lift_box t U
    (((row_unit t).and (Ade.lateU z)).mono (fun r m => ite_eq_left (m.1 m.2))) z ?_)
  intro r
  unfold U
  split
  · assumption
  obtain ⟨y,e⟩ := h r
  have b := (x.isUnit.map (B.diag r)).map (B.map r t.i)
  rw [← e, t.i_NB] at b
  have u : IsUnit y := isUnit_of_dvd_unit
    (Finset.dvd_prod_of_mem (fun j => (B.map r t.job)^[j] y)
      (Finset.mem_range.mpr t.prime.pos)) b
  exact ⟨u.unit,trivial,Units.ext (e.trans (Ade.diag_apply ..).symm)⟩

lemma raw_bridge
    (law : ∀ x, (∃ y, t.NAU y = Ade.diagU x) → ∃ y, t.NU y = x)
    (x : K) (h : ∀ r, ∃ y, t.NB r y = B.diag r x) :
    ∃ y, t.N y = x := by
  by_cases hx : x = 0
  · subst x
    exact ⟨t.i 0, by rw [t.N_i, zero_pow t.prime.ne_zero]⟩
  obtain ⟨y,e⟩ := law _ (lift_raw t (Units.mk0 x hx) h)
  exact ⟨y,Units.ext_iff.mp e⟩
