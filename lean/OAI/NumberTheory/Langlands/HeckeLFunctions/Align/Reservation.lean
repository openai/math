module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Bay
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.DivPull
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Permission.Snap
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Gap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.ContactRules
import OAI.NumberTheory.Langlands.FundamentalCurve.Formula
import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Disc.Jingle

/-!
# Reserve a common marker support and note at the snap pose
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align

open FundamentalCurve TopologicalSpace CompactlySupported Permission
variable {G : Ground} [ContinuousConstSMul G.Z G.Pt]

set_option backward.isDefEq.respectTransparency.types false in
/-- Reservation for the reference comparison at a pair bay. -/
public structure Reservation (w : Bay G) (f : G.Z) (p : C_c(G.Pt, ℝ)) where
  off : f ∉ w.U
  paid : 0 ≤ p
  paidFits : ccSupport p ≤ w.C
  turnFits : ccSupport (G.turn f p) ≤ w.C
  key : C_c(G.Pt, ℝ)
  gap : Gap w.C 0 key
  note : CcOn w.U →ₗ[ℝ] C_c(G.Pt, ℝ)
  mono : Monotone note
  snapNote (a : w.Disc) :
    G.divPull (snap w.isOpen off) (w.graph a) = w.unary 1 (note (w.ink a))
  val (a x) : ((note (w.ink a) x : ℝ) : EReal) = G.D a.face f 1 x
  fits (a) : ccSupport (note (w.ink a)) ≤ w.C
  reserve : w.Disc

open Ground

variable [G.Places] [G.OrbitRules] [T2Space G.Pt]

omit [ContinuousConstSMul G.Z G.Pt] in
lemma get_key (T : Compacts G.Pt) :
    ∃ C k, Gap C 0 k ∧ T ≤ C := by
  obtain ⟨s,h⟩ := T.isCompact.elim_finite_subcover _ OrbitRules.open_fiber
    (fun x _ => Set.mem_iUnion.mpr ⟨_,rfl⟩)
  let C := ⋃ v ∈ s, G.place ⁻¹' {v}
  have hc : IsCompact C := s.finite_toSet.isCompact_biUnion (fun v _ => OrbitRules.compact v)
  have ho : IsClopen C := ⟨hc.isClosed,isOpen_biUnion (fun v _ => OrbitRules.open_fiber v)⟩
  let k := C.indicator (fun _ => (1:ℝ))
  have hk : Function.support k ⊆ C :=
    fun _ hg => by_contradiction (fun g => hg (Set.indicator_of_notMem g _))
  let c : C_c(G.Pt, ℝ) := ⟨⟨k,ho.continuous_indicator continuous_const⟩,
    .of_support_subset_isCompact hc hk⟩
  refine ⟨⟨C,hc⟩, c, ⟨by simp,closure_minimal hk hc.isClosed,fun x hx => ?_⟩,h⟩
  change 0 < C.indicator (fun _ => (1:ℝ)) x
  rw [Set.indicator_of_mem (show x ∈ C from hx)]
  exact zero_lt_one

variable [Pattern.CylRules G.K] [G.IntersectionRules] [G.DivPull]

public lemma reservation {U S : Set G.Z} (hu : IsOpen U) (hs : IsCompact S) (e : S ⊆ U)
    {f} (hf : f ∉ U) {p : C_c(G.Pt, ℝ)} (hp : 0 ≤ p) :
    ∃ (w : Bay G) (R : Reservation w f p), w.U = U ∧ S ⊆ w.S ∧
      ∀ x ∈ S, 0 < R.reserve.cc x := by
  obtain ⟨r,hr⟩ := Disc.exists_reserve hs hu e
  have pos x hx := zero_lt_one.trans (hr x hx)
  obtain ⟨φ,mono,tr,foot⟩ := Ground.diagonal (show f / 1 ∉ U by rwa [div_one])
  obtain ⟨t,bound⟩ := foot ⟨r.face.foot,r.fits⟩
  obtain ⟨C,k,g,H⟩ := get_key (t.val ⊔ (ccSupport p ⊔ ccSupport (G.turn f p)))
  rw [sup_le_iff,sup_le_iff] at H
  let w : Bay G := ⟨U,hu,r.face.carrier,r.face.isCompact,r.fits,C⟩
  have fits (a : w.Disc) : ccSupport (w.ink a).val ≤ r.face.foot := by
    change tsupport a.cc ⊆ r.face.carrier
    rw [a.supp]
    exact a.fits
  refine ⟨w,
    ⟨hf,hp,H.2.1,H.2.2,k,g,(CcOn _).subtype.comp φ,fun _ _ h => mono h,?_,?_,
      fun a => le_trans (bound _ a.nn (fits a)).1 H.1,⟨_,r.prof,Set.Subset.rfl⟩⟩,
    rfl,fun _ hx => Pattern.mem_carrier (pos _ hx),pos⟩
  · intro a
    have d := (G.divPull_spec (snap hu hf)).graph_eq PairIdx.two (w.ink a)
    rw [show @PairIdx.i 2 PairIdx.two = 0 from rfl,
        show @PairIdx.j 2 PairIdx.two = 1 from rfl,snap_0,snap_1] at d
    obtain ⟨q,dq,val⟩ := d rfl
    have eqn : q = (φ (w.ink a)).val := by
      ext x
      rw [val,tr]
      rfl
    rw [eqn] at dq
    exact dq
  · intro a x
    obtain ⟨t',hh⟩ := foot ⟨a.face.foot,a.fits.trans w.subset⟩
    have fit : tsupport a.cc ⊆ a.face.carrier := a.supp.le
    have d := (hh (w.ink a) a.nn fit).2.height x
    change ENNReal.ofReal (Pattern.bulge _ _ _) =
      G.D (Pattern.bulge _ a.cc) f 1 x at d
    have nn : 0 ≤ (φ (w.ink a)).val :=
      (show 0 ≤ φ (w.ink a) from (map_zero φ).symm.le.trans (mono a.nn))
    rw [a.bulge,Pattern.bulge_of_nonneg _ nn] at d
    rw [← d,EReal.coe_ennreal_ofReal,max_eq_left (show (0:ℝ) ≤ _ from nn x)]
    rfl

end OAI.NumberTheory.Langlands.HeckeLFunctions.Align
