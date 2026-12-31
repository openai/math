module

public import OAI.NumberTheory.Langlands.FundamentalCurve.BeamScene.Transverse
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ArtinFinite
public import OAI.NumberTheory.Langlands.SceneAPI

/-! # Escape at a sufficiently large Artin level -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open ArithmeticIntersections Set _root_.Filter _root_.Topology _root_.NumberField Wander

variable {B : Base}

section
open WireSys.SubRightAct
variable [B.R.NeutralTensor] {T : Tower B} {L : T.Level} [L.CompactLaws]

lemma CompactPt.closed_pt : IsClosedEmbedding (pt (L := L)) := by
  refine ⟨isEmbedding_pt, isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr ?_)⟩
  intro x hx
  refine ⟨_, ?_, open_ptOrbit x, MulAction.mem_orbit_self ..⟩
  rintro _ ⟨z,rfl⟩ ⟨y,e⟩
  exact hx ⟨z⁻¹ • y, by rw [pt_smul, e, inv_smul_smul]⟩

lemma tends_generic [HavePointCore] {ι : Type*} {f : ι → L.CompactPt} {l : Filter ι}
    (h : Tendsto (fun i => (f i).label) l cofinite) :
    Tendsto (fun i => (f i).point) l (𝓝 (Point.generic _)) := by
  rw [tendsto_nhds]
  intro s hs hg
  have k : IsCompact (Pt.toPoint ⁻¹' (sᶜ) : Set L.Pt) := by
    apply Pt.embedding.isInducing.isCompact_iff.mpr
    rw [image_preimage_eq_of_subset]
    · exact hs.isClosed_compl.isCompact
    · rw [Pt.range]
      exact fun _ hx e => hx ((mem_singleton_iff.mp e).symm ▸ hg)
  have k' := CompactPt.closed_pt.isCompact_preimage k
  let : TopologicalSpace (Option Nat.Primes) := ⊥
  have : DiscreteTopology (Option Nat.Primes) := ⟨rfl⟩
  have f' := (k'.image CompactPt.isLocallyConstant_label.continuous).finite_of_discrete
  filter_upwards [h.eventually (f'.eventually_cofinite_notMem)] with i hi
  exact not_not.mp (fun hn => hi ⟨f i,hn,rfl⟩)

lemma exists_escape_seq [HavePointCore] (L : T.Level) [L.CompactLaws] :
    ∃ f : ℕ → L.CompactPt,
      Tendsto (fun i => (f i).point) atTop (𝓝 (Point.generic _)) := by
  let e := Infinite.natEmbedding Nat.Primes
  choose f hf using fun i => CompactPt.label_surjective (L := L) (some (e i))
  exact ⟨f, tends_generic ((show Function.Injective (fun i => (f i).label) from fun i j h =>
    e.injective (Option.some_injective _ ((hf i).symm.trans (h.trans (hf j))))).tendsto_cofinite.mono_left
    Nat.cofinite_eq_atTop.ge)⟩

end

variable [B.R.Ambient] [B.Valid] {T : Tower B} [T.Valid] [HaveSpectrum] [HaveStabCompat]
    {F : GField} [Nontrivial (InfinitePlace F)]

private lemma moves (x : (artin T F).CompactPt) :
    ∃ i : (artin T F).K,
      ∀ z : (artin T F).Z, z.1.toAdd ∈ Ioo 0 (Real.log 2) → z.2 = i → z • x.pt ≠ x.pt := by
  cases e : x.label with
  | some p =>
    refine ⟨1, fun z ht _ eq => ?_⟩
    have hz : z • x = x := CompactPt.ext eq
    have tt := (x.times z.1.toAdd).mpr ⟨z, hz, rfl⟩
    rw [e, Place.ratEquiv_symm_some] at tt
    let v := FinPlace.ratEquiv.symm p
    have l : Real.log (v.q : ℝ) ≤ z.1.toAdd := (Place.finite v).isGLB_period.1 ⟨tt, ht.1⟩
    have q : 2 ≤ (v.q : ℝ) := by exact_mod_cast v.one_lt_q
    exact ht.2.not_ge ((Real.log_le_log (by norm_num) q).trans l)
  | none =>
    have : ∃ w : InfinitePlace F, Place.infinite w ≠ x.sector le_rfl := by
      obtain ⟨a,b,h⟩ := exists_pair_ne (InfinitePlace F)
      by_contra! all
      exact h (Place.infinite.inj ((all a).trans (all b).symm))
    obtain ⟨w,hw⟩ := this
    obtain ⟨y, hy⟩ := CompactPt.sector_surjective (T := T) le_rfl (.infinite w)
    dsimp only at hy
    have ey := y.sector_label le_rfl
    have ly : y.label = none := Place.ratEquiv.symm.injective
      (ey.symm.trans (by rw [hy]; simp; exact Subsingleton.elim ..))
    obtain ⟨z,hz⟩ := (x.label_eq y).mp (e.trans ly.symm)
    refine ⟨z.2, fun z' _ eq mov => hw ?_⟩
    have hz' : z' • x = x := CompactPt.ext mov
    rw [← hy, ← hz, x.sector_smul, ← eq, ← x.sector_smul, hz']

open Arith

lemma artin_escape [SceneAPI] [SlopeKit B.R] [EvalPointKit B.R]
    [SingleLevelActionAPI] [RectangleTheory]
    (sp : Spark B.R) :
    ∃ x : (artin T F).Pt, ¬ IsCompact (MulAction.orbit (artin T F).Z x) := by
  let L := artin T F
  obtain ⟨_,_,_,h⟩ := SceneAPI.stage (Valid.level (T := T) (LieQuotient.artin T.K F))
  obtain ⟨seq, esc⟩ := exists_escape_seq L
  let U (i : L.K) : Set L.Z := {z | z.1.toAdd ∈ Ioo 0 (Real.log 2) ∧ z.2 = i}
  have sep : TopologicalSpace.IsSeparable (range (CompactPt.pt (L := L))) :=
    TopologicalSpace.isSeparable_range CompactPt.continuous_pt
  refine (h.escape _ ?_ sp U ?_ ?_ ?_ ?_ sep (fun i => (seq i).pt)
    (fun i => ⟨seq i,rfl⟩) esc).imp (fun x hx k => hx ⟨⟨x,k⟩,rfl⟩)
  · rintro _ ⟨y,rfl⟩
    exact ⟨_, y.eval, y.tangent_eval⟩
  · exact fun i => (isOpen_Ioo.preimage (by fun_prop)).inter
      ((isOpen_discrete ({i} : Set L.K)).preimage continuous_snd)
  · obtain ⟨a,b,c⟩ := exists_between (Real.log_pos (by norm_num : (1:ℝ) < 2))
    exact fun i => ⟨(Multiplicative.ofAdd a,i), ⟨b,c⟩, rfl⟩
  · exact fun _ e => lt_irrefl (0:ℝ) e.1.1
  · rintro _ ⟨y,rfl⟩
    obtain ⟨i,hi⟩ := moves y
    exact ⟨i, fun z hz => hi z hz.1 hz.2⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
