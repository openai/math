module

public import OAI.NumberTheory.Langlands.PostIso
public import OAI.NumberTheory.Langlands.ResolutionLift

/-!
# Reducing the height representation to continuity on test pairs

We only need scalar continuity of a mixed pairing, on the diagonal
(one copy moving and the other fixed).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open ArithmeticIntersections Arith ED TimeGroup
open scoped InnerProductSpace

variable [Division] {R : Arith} [R.NeutralTensor]
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {E : R.wires.SubRightAct (TimeGroup H)}
variable {s : Scalar R} {c c' : Bool}

public structure StageCheck (D : R.wires.SubRightAct (TimeGroup G))
    (s : Scalar R) (c : Bool) : Prop extends D.HeightSetup s c where
  valid : (D.sub.horiz c).Valid c
  lifts (z) : (D.sub.horiz c).Lifts (D.sub.horiz c).toArithModel
    (D.action.act z) (D.translate c z)
  affine (z) : (D.translate c z).Affine (scale z) 0
  rank (z) (X) : (D.sub.horiz c).R.rank ((D.translate c z).g X) =
    (D.sub.horiz c).R.rank X
  diagonal {A : Diagram Unit (D.sub.horiz c).R.B} :
    (D.sub.scalar s c).Horizontal A →
    Continuous (fun z => ((D.sub.scalar s c).pair (A.post (D.translate c z).bundleAF) A 1 1).re)

namespace StageCheck

variable (h : D.StageCheck s c)

include h

theorem linear (z) : (D.translate c z).LinearDegree :=
  ⟨_, h.affine z⟩

theorem scalar' : (D.sub.scalar s c).Valid := D.sub.scalar_valid h.scalar c

theorem sim (z) : (D.sub.scalar s c).Similarity (D.sub.scalar s c)
    (D.translate c z).bundleT (scale z) where
  src := h.scalar'
  tgt := h.scalar'
  preserves := (D.translate c z).target_preserves (fun _ => (D.translate c z).mapUnit_base _)
  rank X := h.rank z ((D.sub.horiz c).R.gen X)
  degree X := by
    simpa only [zero_mul, add_zero] using! h.affine z ((D.sub.horiz c).R.obj X)
  pos := scale_pos z

variable {d : Type} [Fintype d] {A : Diagram d (D.sub.horiz c).R.B}

theorem hor (ha : (D.sub.scalar s c).Horizontal A) (z) :
    (D.sub.scalar s c).Horizontal (A.post (D.translate c z).bundleAF) :=
  (h.sim z).horiz ha

variable [BasedUniqueAPI]

theorem iso_mul (A : Diagram d (D.sub.horiz c).R.B) (z y) :
    ((A.post (D.translate c z).bundleAF).post (D.translate c y).bundleAF).IsoOn
      (A.post (D.translate c (z*y)).bundleAF) Set.univ := by
  refine (A.iso_postSeq ..).trans (Sub.iso_post h.valid A
    ((h.linear z).seq (h.linear y)) (h.linear (z*y)) ?_)
  intro X p
  rw [BasedTMap.seq_toBasedAddMap, BasedAddMap.seq_cut, h.lifts, h.lifts, h.lifts,
    RightAct.act_mul_app]

theorem iso_cross (k : E.StageCheck s c') (A : Diagram d (D.sub.horiz c).R.B)
    {m : BasedMap (D.sub.horiz c).F (E.sub.horiz c').F}
    (hi : D.sub.IsInclusion E.sub m)
    (z : TimeGroup G) (y : TimeGroup H)
    (he : ∀ ⦃X : R.N⦄ ⦃p : R.wires.pred X⦄, D.sub.mem p → D.eval z p = E.eval y p) :
    ((A.post (D.translate c z).bundleAF).post m.bundleAF).IsoOn
      ((A.post m.bundleAF).post (E.translate c' y).bundleAF) Set.univ := by
  refine (A.iso_postSeq _ m.toBasedTMap).trans (Diagram.IsoOn.trans
    (Sub.iso_post h.valid A ((h.linear z).seq m.linearDegree)
      (m.linearDegree.seq (k.linear y)) ?_) (A.iso_postSeq ..).symm)
  intro X p
  rw [BasedTMap.seq_toBasedAddMap, BasedAddMap.seq_cut, BasedTMap.seq_toBasedAddMap,
    BasedAddMap.seq_cut, h.lifts, hi.cut, hi.cut, k.lifts]
  apply congrArg
  apply E.sub.incl.injective
  rw [← E.eval_incl]
  change D.sub.incl (D.action.act z p) = E.eval y (D.sub.incl p)
  rw [← D.eval_incl, he (D.sub.incl_mem p)]

end StageCheck

omit [Division] in
private theorem pack [IsTopologicalGroup G] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (i : G → V →ₗᵢ[ℂ] V) {s : Set V} (hd : Dense s)
    (mul : ∀ v ∈ s, ∀ z y, i y (i z v) = i (z * y) v)
    (diagonal : ∀ v ∈ s, Continuous (fun z => (⟪v, i z v⟫_ℂ).re)) :
    ∃ a : UAct G V, ∀ z v, a.ρ z⁻¹ v = i z v := by
  have seq (v) (z y) : i y (i z v) = i (z * y) v :=
    closure_minimal (fun _ hv => mul _ hv _ _)
      (isClosed_eq ((i y).continuous.comp (i z).continuous) (i (z*y)).continuous)
      (hd v)
  have one (v) : i 1 v = v :=
    (i 1).injective (by rw [seq, one_mul])
  let ρ : G →* V →L[ℂ] V :=
    { toFun := fun z => (i z⁻¹).toContinuousLinearMap
      map_one' := by rw [inv_one]; ext v; exact one v
      map_mul' := by intros; rw [mul_inv_rev]; ext v; exact (seq v ..).symm }
  suffices cont : Continuous (fun p : V × G => i p.2 p.1) by
    refine ⟨⟨ρ, fun v => cont.comp ((continuous_const (y := v)).prodMk continuous_inv),
      fun z v => (i z⁻¹).norm_map v⟩, ?_⟩
    exact fun z v => show i z⁻¹⁻¹ v = _ by rw [inv_inv]
  apply continuous_prod_of_dense_continuous_lipschitzWith _ 1 hd _ (fun z => (i z).isometry.lipschitzWith)
  intro v hv
  refine continuous_iff_continuousAt.mpr (fun z => tendsto_iff_dist_tendsto_zero.mpr ?_)
  have c : Continuous (fun y => dist (i y v) (i z v)) := by
    have g := (diagonal v hv).comp (continuous_const (y := z) |>.mul continuous_inv)
    refine (((continuous_const (y := ‖v‖^2) |>.sub ((continuous_const (y := 2)).mul g)).add
      (continuous_const (y := ‖v‖^2))).sqrt).congr ?_
    intro y
    change √(‖v‖^2 - 2 * (⟪v, i (z * y⁻¹) v⟫_ℂ).re + ‖v‖^2) = _
    rw [← Real.sqrt_sq dist_nonneg, ← (i y⁻¹).dist_map (i y v), seq, seq, mul_inv_cancel, one,
      dist_eq_norm, norm_sub_sq (𝕜 := ℂ), (i _).norm_map]
    rfl
  simpa only [dist_self] using c.tendsto z

variable [BasedUniqueAPI] [Division.Laws] [PencilExtension.{0}]

omit [BasedUniqueAPI] [Division.Laws] [PencilExtension] [Division] in
omit [Group G] [TopologicalSpace G] in
private theorem sqrt_ne (z : TimeGroup G) : (Real.sqrt (scale z) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (scale_pos z)).ne'

namespace StageCheck

variable (h : D.StageCheck s c)
local notation "V" => D.sub.hvec s c

include h

theorem law : D.HeightLaw s c := by
  let := h.group
  let := h.coherent
  refine ⟨h.sim, UAct.pick_spec ?_⟩
  have m (z) : ∃ i : D.sub.height s c →ₗᵢ[ℂ] D.sub.height s c,
      ∀ ⦃d : Type⦄ [Fintype d] ⦃A : Diagram d (D.sub.horiz c).R.B⦄,
        (D.sub.scalar s c).Horizontal A → ∀ x,
          (Real.sqrt (scale z) : ℂ) • i (V A x) = V (A.post (D.translate c z).bundleAF) x :=
    (h.sim z).exists_isometry (D.sub.isHeight h.scalar c) (D.sub.isHeight h.scalar c)
  choose i e using m
  suffices ∃ a : UAct (TimeGroup G) (D.sub.height s c), ∀ z v, a.ρ z⁻¹ v = i z v by
    obtain ⟨a,g⟩ := this
    exact ⟨a, by intro _ _ A ha x z; rw [g, e z ha]⟩
  apply pack i (D.sub.dense_hvec h.scalar c)
  · rintro _ ⟨A,ha,rfl⟩ z y
    apply smul_right_injective _ (sqrt_ne (z*y))
    dsimp only
    rw [e _ ha, scale_mul, mul_comm, Real.sqrt_mul (scale_pos y).le, Complex.ofReal_mul,
      mul_smul, ← map_smul, e z ha, e y (h.hor ha z)]
    exact D.sub.hvec_iso h.scalar c (h.hor (h.hor ha z) y) (h.hor ha _) (h.iso_mul A z y) 1
  · rintro _ ⟨A,ha,rfl⟩
    apply ((h.diagonal ha).div continuous_scale.sqrt
      (fun z => (Real.sqrt_pos.2 (scale_pos z)).ne')).congr
    intro z
    dsimp only [Pi.div_apply]
    rw [← D.sub.inner_hvec h.scalar (h.hor ha z) ha, ← e z ha, inner_smul_right,
      Complex.re_ofReal_mul]
    exact mul_div_cancel_left₀ _ (Real.sqrt_pos.2 (scale_pos z)).ne'

omit h [BasedUniqueAPI] [Division.Laws] [PencilExtension] [Division] in
private theorem intertwine {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {X Y : Submodule ℂ W} {s : Set X} (hd : Dense s) (hle : X ≤ Y)
    (f : X →L[ℂ] X) (g : Y →L[ℂ] Y)
    (h : ∀ x ∈ s, ∃ y : Y, x.val = y.val ∧ (f x).val = (g y).val) :
    ∀ (x : X) (y : Y), x.val = y.val → (f x).val = (g y).val := by
  let j := Submodule.inclusion hle
  have cj : Continuous j := continuous_induced_rng.mpr continuous_subtype_val
  intro x y e
  rw [← (Subtype.ext e : j x = y)]
  refine closure_minimal ?_ (isClosed_eq f.continuous.subtype_val
    (g.continuous.comp cj).subtype_val) (hd x)
  intro a ha
  obtain ⟨b,t,r⟩ := h a ha
  rw [← (Subtype.ext t : j a = b)] at r
  exact r

theorem match_of_le [BasedLifts] (k : E.StageCheck s c') (hle : D.sub ≤ E.sub) (hc : c ≤ c') :
    D.HeightMatch E s c c' := by
  let := h.coherent
  obtain ⟨m,hi⟩ := Sub.exists_inclusion hle hc h.valid k.valid
  have sim := Sub.based_similarity h.scalar m
  intro z y hs he
  refine intertwine (D.sub.dense_hvec h.scalar c) (hi.height h.scalar h.valid k.valid).le
    ((D.heightAct s c).ρ z⁻¹) ((E.heightAct s c').ρ y⁻¹) ?_
  rintro _ ⟨A,ha,rfl⟩
  let B := A.post m.bundleAF
  have hb : (E.sub.scalar s c').Horizontal B := sim.horiz ha
  refine ⟨E.sub.hvec s c' B 1, hi.hvec h.scalar h.valid k.valid ha 1, ?_⟩
  apply smul_right_injective _ (sqrt_ne z)
  dsimp only
  rw [← Submodule.coe_smul_of_tower, ← h.law.action ha,
    hs, ← Submodule.coe_smul_of_tower, ← k.law.action hb, hi.hvec h.scalar h.valid k.valid (h.hor ha z)]
  apply congrArg
  exact E.sub.hvec_iso k.scalar c' (sim.horiz (h.hor ha z)) (k.hor hb y)
    (h.iso_cross k A hi z y he) _

end StageCheck

public theorem toAPI [Resolutions] [BasedLifts]
    (check : ∀ {R : Arith} [R.NeutralTensor] {s : Scalar R} {c : Bool}
      {G : Type} [Group G] [TopologicalSpace G]
      {D : R.wires.SubRightAct (TimeGroup G)},
      D.HeightSetup s c → D.StageCheck s c) :
    _root_.OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI where
  law hd := (check hd).law
  inclusion {R} _ {s c c' U V} coh hs form hle hc := by
    let := coh
    have w := V.horiz_valid c' form
    have v := U.horiz_valid c (fun e =>
      form (Bool.eq_true_of_true_le (e ▸ hc)))
    obtain ⟨_,hi⟩ := Sub.exists_inclusion hle hc v w
    exact hi.height hs v w
  match_of_le hd he hle hc := (check hd).match_of_le (check he) hle hc

end OAI.NumberTheory.Langlands.WireSys.SubRightAct
