module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.Determinant
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Growth
public import OAI.NumberTheory.Transcendence.Groups.RSys.Extract
import OAI.NumberTheory.Transcendence.Groups.Affine.Descent
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean
import OAI.NumberTheory.Transcendence.Groups.RationalPoint
import OAI.NumberTheory.Transcendence.Groups.Representation.Basic

/-!
# Recovering the Hodge cocharacter

Suppose Y is our "anchor": we can test membership in its de Rham Hodge
filtration (only a semidecision!), and it has a Tate slot (weight 1).
Suppose also the joint group of X and Y has explicit recovery of the first
slot from the second.

Here we define a certificate, testable using the above data and equations
for the joint period torsor. It will yield the Hodge cocharacter class of
X and its de Rham filtration. The idea is to guess two weighted bases and
a joint period point. Verify filtration membership on Y; the determinant
character rule pins down this seeming lower bound as the exact filtration.
In fact, for Y we even have the filter-limit property from
`Groups.Hodge.Generate`. This transports to X via the recovery formula,
so gives the desired outputs on X too.
-/

@[expose] public noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence

namespace MumfordTate.MuCert

open Groups

variable {K : IntermediateField ℚ ℂ}
  {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

/-- Anchor assumptions at the Tate slot. -/
structure Anchor (Y : Sys K n) (j : n) : Prop where
  tate : Round.Tate (Y.mt RI.hod) j
  weight (t : ℂˣ) : Round.tau j (Y.T (.hod (t,1))) = (t : ℂ)

lemma anchor_sum (Y : Sys K n) {t : Sys K Unit}
    (ht : Round.PositiveTate t RI.hod) : Anchor (Y.sum t) (.inr ()) :=
  ⟨Round.tate_sum_mt Y t _, Round.tau_sum_hodge _ ht⟩

/-- Our test. Guess two weighted bases (w,b) and (z,c), and a joint
period point (p,q). The final column tests will use only the anchor. -/
def Cert (X : Sys K m) (Y : Sys K n) (j : n)
    (w : m → ℤ) (z : n → ℤ) (b : GL m ℂ) (c : GL n ℂ)
    (p : GL m ℂ) (q : GL n ℂ) : Prop :=
  glSum (p,q) ∈ zClosureOver qbar {(X.sum Y).P} ∧
  (∀ t, glSum (weightedBasisHom w b t, weightedBasisHom z c t)
    ∈ (X.sum Y).mt RI.hod) ∧
  (∀ t, Round.tau j (weightedBasisHom z c t) = (t : ℂ)) ∧
  ∀ i, (q * c).val.col i ∈ Y.FdR RI.hod (z i)

/-- The guaranteed output on the first system. -/
structure Answer (X : Sys K m) (w : m → ℤ) (b p : GL m ℂ) : Prop where
  mu : ∃ g ∈ X.mt RI.hod, ∀ t, X.T (.hod (t,1)) =
    g * weightedBasisHom w b t * g⁻¹
  torsor : X.P⁻¹ * p ∈ X.mt RI.hod
  fil (i : ℤ) : X.FdR RI.hod i = weightedBasisFil w (p * b) i

variable {X : Sys K m} {Y : Sys K n} {j : n}

open Filter Topology

private theorem transfer {e A B} (h : X.JointExtract Y e A B)
    {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → GL m ℂ} {g : ι → GL n ℂ}
    (hfg : ∀ i, (f i,g i) ∈ X.joint Y)
    (hg : ∃ a, Tendsto g l (𝓝 a)) :
    ∃ b, Tendsto f l (𝓝 b) := by
  obtain ⟨a,ha⟩ := hg
  have haY := Y.zClosed_group.isClosed_euclidean.mem_of_tendsto ha
    (Eventually.of_forall fun i => (X.joint_le Y (hfg i)).2)
  obtain ⟨b,hb⟩ := (X.mem_group_iff_joint_right Y).mp haY
  let r (y : GL n ℂ) :=
    A.map (algebraMap ℚ ℂ) * (e.eval y).val * B.map (algebraMap ℚ ℂ)
  have hr : Continuous r :=
    Regular.continuous_euclidean ((regular_const.matrix_mul
      e.regular_eval.units_val).matrix_mul regular_const)

  have hind : IsInducing (Units.val : GL m ℂ → Matrix m m ℂ) := by
    refine (Units.isEmbedding_val_mk' (f := Inv.inv) ?_
      (fun u => (coe_units_inv u).symm)).isInducing
    intro C hC
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((isUnit_iff_isUnit_det _).mp hC).ne_zero
  refine ⟨b, hind.tendsto_nhds_iff.mpr ?_⟩
  rw [h _ _ hb]
  exact ((hr.tendsto _).comp ha).congr fun i => (h _ _ (hfg i)).symm

private lemma pair_mt {g h} (p : glSum (g,h) ∈ (X.sum Y).mt RI.hod) :
    g ∈ X.mt RI.hod ∧ h ∈ Y.mt RI.hod ∧ (g,h) ∈ X.joint Y := by
  let X' := X.restrict ⊤ RI.hod
  let Y' := Y.restrict ⊤ RI.hod
  obtain ⟨a,b⟩ := X'.joint_le Y' ((X'.mem_joint Y').mpr p)
  exact ⟨a,b,(X.mem_joint Y).mpr ((X.sum Y).mt_le_group _ p)⟩

/-- Determinant rule on the anchor. -/
lemma Anchor.det [RatGenMHS] [RegularMu]
    (ha : Anchor Y j) (hY : Y.IsMHS RI.hod) :
    ∃ z : ℤ, ∀ g ∈ Y.mt RI.hod, g.val.det = Round.tau j g ^ z := by
  apply Round.CharacterLaw.det_zpow _ ha.tate
  exact Round.characterLaw_of_mt hY (Y.zClosed_mt _) (Y.definedOver_mt _)
    ha.tate ha.weight le_rfl (by simp)

variable {w : m → ℤ} {z : n → ℤ} {b p : GL m ℂ} {c q : GL n ℂ}

/-- Correctness of the test. -/
lemma Cert.sound [RatGenMHS] [RegularMu] {e A B}
    (hc : Cert X Y j w z b c p q)
    (ha : Anchor Y j)
    (hex : X.JointExtract Y e A B)
    (hx : X.Exhausts RI.hod)
    (hy : Y.IsMHS RI.hod)
    (ht : (X.sum Y).TorsorComparison) :
    Answer X w b p := by
  obtain ⟨hp,hc,he,hcol⟩ := hc
  obtain ⟨d,hd⟩ := ha.det hy
  obtain ⟨wx,bx,ex⟩ := hx.exists_basis
  let μ := weightedBasisHom wx bx
  have hμ (t) : μ t = X.T (.hod (t,1)) := (ex t).symm
  obtain ⟨M,hM⟩ := hy
  have hν (t) : M.mu t = Y.T (.hod (t,1)) := (hM.act _).symm
  have hc' := fun t => pair_mt (hc t)
  rw [ht.generic_qbar, Set.mem_ofPred_eq, RSys.sum_P, ← map_inv, ← map_mul] at hp
  obtain ⟨hg,_,hpair⟩ := pair_mt (X := X) (Y := Y) (g := X.P⁻¹ * p) (h := Y.P⁻¹ * q) hp
  have ly := RSys.fdr_limit_of_cols z c hν q (fun t => by
    rw [hν, hd _ (Y.T_mem_mt _ _), hd _ (hc' t).2.1, ha.weight, he]) hcol
  have lx : HasFilterLimit μ (weightedBasisHom w b) (X.P⁻¹ * p) := by
    refine transfer hex (fun t => ?_) ly
    rw [hμ, hν]
    exact (X.joint Y).mul_mem
      ((X.joint Y).mul_mem (X.T_mem_joint Y _) hpair) (hc' t⁻¹).2.2
  obtain ⟨g, hg', he⟩ := lx.conjugate (X.zClosed_mt _)
    (fun _ => by rw [hμ]; exact X.T_mem_mt _ _) (fun t => (hc' t).1) hg
  exact ⟨⟨g,hg',fun t => (ex t).trans (he t)⟩, hg, hx.fdr_of_limit w b hμ p lx⟩

variable (X Y j w z)

private abbrev Params (m n : Type) [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n] :=
  (GL m ℂ × GL n ℂ) × GL m ℂ × GL n ℂ

private def locus : Set (Params m n) :=
  {r | Cert X Y j w z r.1.1 r.1.2 r.2.1 r.2.2}

private lemma zClosed_locus : ZClosed (locus X Y j w z) := by
  have hw (t) : Regular (fun r : Params m n => weightedBasisHom w r.1.1 t) :=
    (regular_fst.fst.mul regular_const).mul regular_fst.fst.inv
  have hz (t) : Regular (fun r : Params m n => weightedBasisHom z r.1.2 t) :=
    (regular_fst.snd.mul regular_const).mul regular_fst.snd.inv
  unfold locus Cert
  simp only [Set.ofPred_and]
  refine .inter ?_ (.inter (zClosed_setOf_forall fun t => ?_)
    (.inter (zClosed_setOf_forall fun t => ?_) (zClosed_setOf_forall fun i => ?_)))
  · exact zClosed_zClosureOver.preimage (regular_glSum.comp regular_snd)
  · exact ((X.sum Y).zClosed_mt _).preimage
      (regular_glSum.comp ((hw t).prodMk (hz t)))
  · exact ((Round.regular_tau j).comp (hz t)).zClosed_eq regular_const
  · apply VRegular.zClosed_mem
    exact vRegular_pi_complex.mpr (regular_pi fun a =>
      (regular_snd.snd.mul regular_fst.snd).units_val.matrix_apply a i)

private lemma twist_weighted (σ : GalC) (t : ℂˣ) :
    twist σ (weightedBasisHom w b t) =
      weightedBasisHom w (twist σ b) (twist σ t) :=
  map_weightedBasisHom _ _ _ (σ.toRingHom)

private lemma defined_locus (hf : ∀ i, DefinedOver qbar (SetLike.coe (Y.FdR RI.hod i))) :
    DefinedOver qbar (locus X Y j w z) := by
  rintro σ hσ ⟨⟨b,c⟩,p,q⟩ h
  change Cert X Y j w z b c p q at h
  change Cert X Y j w z (twist σ b) (twist σ c) (twist σ p) (twist σ q)
  obtain ⟨hp,hc,he,hcol⟩ := h
  refine ⟨?_,fun t => ?_,fun t => ?_,fun i => ?_⟩
  · rw [← twist_glSum]
    exact definedOver_zClosureOver _ hσ hp
  · obtain ⟨t,rfl⟩ := twist_surjective σ t
    rw [← twist_weighted, ← twist_weighted, ← twist_glSum]
    exact (X.sum Y).definedOver_mt _ _ (.rat _) (hc t)
  · obtain ⟨t,rfl⟩ := twist_surjective σ t
    rw [← twist_weighted]
    exact congrArg σ (he t)
  · rw [← twist_mul]
    exact hf _ _ hσ (hcol i)

private lemma rp_split {A B : Type} [HasSigma A] [HasSigma B] {a : A} {b : B}
    (h : IsRationalPoint qbar (a,b)) :
    IsRationalPoint qbar a ∧ IsRationalPoint qbar b :=
  ⟨fun _ hx => congrArg Prod.fst (h _ hx), fun _ hx => congrArg Prod.snd (h _ hx)⟩

variable {X Y j}

/-- The test will succeed for some algebraic parameters. -/
lemma exists_cert (ha : Anchor Y j) (hx : X.Exhausts RI.hod)
    (hy : Y.Exhausts RI.hod) (hf : ∀ i, DefinedOver qbar (SetLike.coe (Y.FdR RI.hod i))) :
    ∃ w z b c p q, Cert X Y j w z
      (GeneralLinearGroup.map (algebraMap qbar ℂ) b)
      (GeneralLinearGroup.map (algebraMap qbar ℂ) c)
      (GeneralLinearGroup.map (algebraMap qbar ℂ) p)
      (GeneralLinearGroup.map (algebraMap qbar ℂ) q) := by
  obtain ⟨w,b,hb⟩ := hx.exists_basis
  obtain ⟨z,c,hc,hc'⟩ := hy.exists_basis_fil
  have hn : (locus X Y j w z).Nonempty := by
    refine ⟨((b,c),X.P,Y.P), ?_⟩
    change Cert X Y j w z b c X.P Y.P
    refine ⟨subset_zClosureOver (Set.mem_singleton _), fun t => ?_, fun t => ?_, fun i => ?_⟩
    · rw [← hb, ← hc]
      exact (X.sum Y).T_mem_mt _ _
    · rw [← hc]; exact ha.weight t
    · exact ⟨_,hc' i,rfl⟩
  obtain ⟨⟨⟨b',c'⟩,p,q⟩,h,hr⟩ :=
    (zClosed_locus X Y j w z).exists_isRationalPoint (defined_locus _ _ _ _ _ hf) hn
  obtain ⟨h₁,h₂⟩ := rp_split hr
  obtain ⟨b,rfl⟩ := isRationalPoint_gl_iff_range.mp (rp_split h₁).1
  obtain ⟨c,rfl⟩ := isRationalPoint_gl_iff_range.mp (rp_split h₁).2
  obtain ⟨p,rfl⟩ := isRationalPoint_gl_iff_range.mp (rp_split h₂).1
  obtain ⟨q,rfl⟩ := isRationalPoint_gl_iff_range.mp (rp_split h₂).2
  exact ⟨w,z,b,c,p,q,h⟩

end MumfordTate.MuCert

end OAI.NumberTheory.Transcendence
