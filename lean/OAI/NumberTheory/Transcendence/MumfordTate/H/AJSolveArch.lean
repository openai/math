module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJSolveExtension
public import OAI.NumberTheory.Transcendence.MumfordTate.G.CoreDefs
import OAI.NumberTheory.Transcendence.Groups.Hodge.System
import OAI.NumberTheory.Transcendence.Groups.Hodge.Sum
import OAI.NumberTheory.Transcendence.Groups.RSys.Weights

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

open Matrix Groups RSys Function

variable {K : IntermediateField ℚ ℂ} {P : H.Pred K} {ℓ : Nat.Primes} {S : Ramification K}
variable {b : Type} [DecidableEq b] [Fintype b] {Y : Sys K b}

local notation "𝟙" => RSys.unit K (RI K)

private lemma piece_unit (v) : v ∈ (𝟙).hodgePiece RI.hod 0 :=
  mem_hodgePiece_zero_iff.mpr fun _ => by simp

private lemma F_unit (v) : v ∈ (𝟙).F RI.hod 0 :=
  (𝟙).hodgePiece_le_F RI.hod 0 (piece_unit v)

omit [DecidableEq b] in
private lemma surj : Surjective (fromCols (0 : Matrix Unit b ℂ) (1 : Matrix Unit Unit ℂ)).mulVec :=
  fun v => ⟨Sum.elim 0 v, by simp [fromCols_mulVec]⟩

private lemma exact_seq (v : b ⊕ Unit → ℂ) (hv : fromCols (0 : Matrix Unit b ℂ) 1 *ᵥ v = 0) :
    v ∈ (fromRows (1 : Matrix b b ℂ) 0).mulVecLin.range := by
  simp [fromCols_mulVec] at hv
  exact ⟨v ∘ Sum.inl, by simp [fromRows_mulVec, ← hv]⟩

section

variable (x : Extension P (RSys.unit K (RI K)) Y)
variable (hx : x.X.Comparison) (hy : Y.Comparison) (pureY : Y.PureWeight RI.hod (-1))

include hx hy pureY in
private lemma W_ext (v) : v ∈ x.X.W RI.hod 0 := by
  let π := fromCols (0 : Matrix Unit b ℂ) (1 : Matrix Unit Unit ℂ)
  have lift : π.mulVecLin v ∈ (x.X.W RI.hod 0).map π.mulVecLin := by
    rw [x.right.map_W_of_epi hx.mhs.exhausts surj]
    exact (𝟙).hodgePiece_le_W RI.hod 0 (piece_unit _)
  obtain ⟨w,hw,e⟩ := lift
  suffices v - w ∈ x.X.W RI.hod 0 from (sub_add_cancel v w ▸ Submodule.add_mem _ this hw)
  obtain ⟨t,ht⟩ := exact_seq (v - w) (show π.mulVecLin _ = 0 by rw [map_sub,e,sub_self])
  have mono : Y.W RI.hod (-1) ≤ Y.W RI.hod 0 :=
    iSup_mono fun i => iSup_le fun h => le_iSup_of_le (h.trans (by decide)) le_rfl
  rw [pureY.W_top hy.mhs.exhausts] at mono
  exact x.left.map_W_le _ _ ⟨_, mono Submodule.mem_top, ht⟩

include hy pureY in
private lemma zero_diff (v) (h : v ∈ x.X.hodgePiece RI.hod 0)
    (e : fromCols (0 : Matrix Unit b ℂ) 1 *ᵥ v = 0) : v = 0 := by
  have s := x.left.strict_hodgePiece hy.mhs.exhausts 0
  rw [pureY.hodgePiece_eq_bot (by decide), Submodule.map_bot] at s
  exact s.ge ⟨h, exact_seq _ e⟩

include hx hy pureY in
private lemma invariant_iff_F (v) (vr : IsRationalPoint ℚ v) :
    x.X.IsInvariant v ↔ v ∈ x.X.F RI.hod 0 := by
  refine ⟨fun h => x.X.hodgePiece_le_F RI.hod 0
    (mem_hodgePiece_zero_iff.mpr fun t => h.fixed _), fun vf => ?_⟩
  obtain ⟨M,hm⟩ := hx.mhs
  have fix : ∀ g ∈ zIdentityComponent x.X.group, g.val *ᵥ v = v := by
    have h : M.IsHodge v :=
      ⟨vr, hm.W_eq ▸ W_ext x hx hy pureY v, hm.F_eq ▸ vf⟩
    rw [← hx.mt_eq, hm.mt_eq]
    exact ((M.isHodge_iff_mt v).mp h).2
  refine isInvariant_iff_gen.mpr ⟨vr, fun i => sub_eq_zero.mp (zero_diff x hy pureY _ ?_ ?_)⟩
  · refine mem_hodgePiece_zero_iff.mpr fun t => ?_
    let a := x.X.T (RI.hod t)
    let g := x.X.gen i
    have ha := hx.mt_eq ▸ x.X.T_mem_mt RI.hod t
    have hc := (le_normalizer_zIdentityComponent _
      (x.X.group.inv_mem (x.X.gen_mem_group i)) a).mp ha
    rw [mulVec_sub, fix a ha, mulVec_mulVec,
      show a.val * g.val = g.val * (g⁻¹ * a * g⁻¹⁻¹).val from
        congrArg Units.val (show a * g = g * (g⁻¹ * a * g⁻¹⁻¹) by group), ← mulVec_mulVec, fix _ hc]
  · rw [mulVec_sub, mulVec_mulVec, x.right.gen_comm]
    simp

end

variable {B : Space (GK K)} (c : Coords B Y)
variable (m : IntegralData P ℓ S (RSys.unit K (RI K)) Y)

private lemma aCol_exists (R : Matrix b Unit ℂ → Prop) :
    (∃ f : Matrix b Unit ℤ, R (f.map (algebraMap ℤ ℂ))) ↔ ∃ a, R (c.aCol a) := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨a,e⟩ := c.aCol_range (f.map (algebraMap ℤ ℂ)) (fun i _ => intCast_mem _ _)
    exact ⟨a,e ▸ hf⟩
  · rintro ⟨a,h⟩
    refine ⟨replicateCol Unit (c.z a), ?_⟩
    convert h using 1
    exact Matrix.ext fun _ _ => (c.arch_j _ _).symm

/-- Condition on a vector over 1. -/
private def High (x : Extension P 𝟙 Y) (t : B.arch.D) : Prop :=
  Sum.elim (c.arch t) 1 ∈ x.X.F RI.hod 0

private lemma high_exists (x : Extension P 𝟙 Y) (hx : x.X.Comparison) :
    ∃ t, High c x t := by
  obtain ⟨v,hv,e⟩ := (x.right.map_F_of_epi hx.mhs.exhausts surj 0).ge (F_unit 1)
  simp [fromCols_mulVec] at e
  exact ⟨c.arch.symm (v ∘ Sum.inl), by simpa [High, ← e]⟩

private lemma zero_iff_high (x : Extension (TI P ℓ S) 𝟙 Y)
    (g : Good P) (ty : TI P ℓ S Y) (hx : x.X.Comparison)
    (hy : Y.Comparison) (pureY : Y.PureWeight RI.hod (-1)) :
    m.cls x = 0 ↔ ∃ t, High c x (B.arch.j t) := by
  rw [m.zero_iff g.toTensorClosed (unit_TI g) ty (g.etale g.unit) hy.etale,
      aCol_exists c (fun f => (𝟙).IsHom x.X (fromRows f 1))]
  refine exists_congr fun t => ?_
  let v : b ⊕ Unit → ℂ := Sum.elim (c.arch (B.arch.j t)) 1
  have e : replicateCol Unit v = fromRows (c.aCol t) 1 := by
    ext (i|⟨⟩) ⟨⟩
    · rfl
    · simp [v]
  have vr : IsRationalPoint ℚ v := by
    rw [← isRationalPoint_replicateCol_iff (m := Unit), e]
    exact (c.aCol_over _).rational.fromRows isRationalPoint_one
  rw [← e]
  exact invariant_iff_F x hx hy pureY v vr

private lemma high_class (x : Extension P 𝟙 Y) (hy : Y.Comparison)
    {t} (ht : High c x t) :
    B.arch.cl t = 0 ↔ ∃ w, High c x (B.arch.j w) := by
  have inj : Injective (fromRows 1 (0 : Matrix Unit b ℂ) : Matrix (b ⊕ Unit) b ℂ).mulVec := by
    intro r s e
    simp only [fromRows_mulVec, one_mulVec] at e
    exact funext fun i => congrFun e (.inl i)
  have key (r) : t - r ∈ B.arch.F ↔ High c x r := by
    rw [c.arch_F, ← x.left.comap_F_of_mono hy.mhs.exhausts inj, Submodule.mem_comap]
    have e : (fromRows 1 (0 : Matrix Unit b ℂ) : Matrix (b ⊕ Unit) b ℂ).mulVecLin
        (c.arch (t-r)) = Sum.elim (c.arch t) 1 - Sum.elim (c.arch r) 1 := by
      ext (i|i) <;> simp [fromRows_mulVec]
    rw [e]
    exact Submodule.sub_mem_iff_right _ ht
  rw [ArchSpace.cl, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_sup]
  constructor
  · rintro ⟨a,ha,_,⟨w,rfl⟩,he⟩
    exact ⟨w, (key _).mp (by rwa [← he, add_sub_cancel_right])⟩
  · rintro ⟨w,hw⟩
    exact ⟨_, (key _).mpr hw, _, ⟨w,rfl⟩, sub_add_cancel _ _⟩

variable {V : Space (GK K)} {v : Type} [DecidableEq v] [Fintype v]
  {Z : Sys K v} (d : Coords V Z) (i : B.Map V) (u : V.arch.M)

private lemma high_iff (x : Extension P 𝟙 Y) (hx : x.X.Comparison)
    (inc : x.X.IsHom (Z.sum 𝟙) (inclusion c d i u)) (t) :
    High c x (-t) ↔ V.arch.j u - i.d t ∈ V.arch.F := by
  have vec : d.aCol u *ᵥ 1 = d.arch (V.arch.j u) := by
    ext
    simp [Coords.aCol, mulVec, dotProduct]
  rw [High, ← inc.comap_F_of_mono hx.mhs.exhausts (inclusion_inj ..), Submodule.mem_comap,
    sum_F, mem_sumSub, and_iff_left (F_unit _), d.arch_F]
  simp [inclusion, fromBlocks_mulVec, vec, mulVec_neg, c.mat_arch, sub_eq_neg_add]

lemma soluble_of_unram (g : Good P) (int : IntegralExtensions P)
    (cmp : ∀ {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}, P X → X.Comparison)
    (ram : ∀ {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}, P X →
      X.PureWeight RI.hod (-1) → ∃ ℓ S, Unram P ℓ S X) :
    Soluble P where
  good := by
    rintro _ ⟨_,_,hy,⟨c⟩⟩ p
    exact c.good p (g.etale hy)
  solver := by
    rintro B ⟨b,Y,hy,⟨c⟩,py⟩
    obtain ⟨ℓ,S,ry⟩ := ram hy py
    have ty : TI P ℓ S Y := ⟨ry.obj, c.zFrame (g.etale hy)⟩
    obtain ⟨m⟩ := int ℓ S 𝟙 Y (unit_TI g) ty
    apply Space.solver_of_matched m.finite (matched c m g hy)
    rintro V ⟨v,Z,hz,⟨d⟩⟩ i u y h
    obtain ⟨x,fit,inc⟩ := extension_of_lift c m d i u g ry hz y h
    have hx := cmp x.mem.1.1
    have iff := high_iff c d i u x hx inc
    obtain ⟨t,ht⟩ := high_exists c x hx
    refine ⟨_,fit, ⟨_, -t, rfl, (iff _).mp (by rwa [neg_neg])⟩, ?_⟩
    rintro _ ⟨a,rfl,ha⟩
    rw [zero_iff_high c m x g ty hx (cmp hy) py,
      ← high_class c x (cmp hy) ((iff _).mpr ha), map_neg, neg_eq_zero]

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
