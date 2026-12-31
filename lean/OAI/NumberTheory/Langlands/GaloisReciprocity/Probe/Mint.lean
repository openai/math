module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Factory
public import OAI.NumberTheory.Langlands.Reel.Water

/-!
# Reel printing for Paper 8
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open ArithmeticGeometry.Langlands RepresentationTheory.Langlands

open Set _root_.Filter Reel LinearAlgebra.Langlands.MatrixTape

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
  {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S} {D : Hub}

def Wet (d : ProbeData ι S) (u : Site ι) : Prop :=
  ∀ (w : d.Wire u.1.K), w.Valid u.2.loc → ∀ p g i,
    Buffered u.1 (w.α p g i) (d.coldCoeff p g i) ∧
    Buffered u.1 (w.β p g i) (d.hotCoeff p g i)

private lemma model (j : Port D ι) (w : d.Wire D.K)
    (h : w.Valid j.loc) (i) :
    ∃ M : MatRep (integers D.K) S (Fin (d.size i)), Continuous M ∧
      Models j (d.V i) M ∧ ∀ g a b, ↑(M g a b) = w.rho g i a b := by
  let σ := (integers D.K).toSubring.subtype
  have mem g a b : block w.rho i g a b ∈ range σ :=
    ⟨⟨_, le_trans (norm_le_pi_norm (flat (w.rho g)) ⟨i,a,b⟩) (h.integral g)⟩,rfl⟩
  obtain ⟨M,c,e⟩ := descend_matrix σ Topology.IsEmbedding.subtypeVal (block w.rho i)
    (continuous_pi_iff.mp h.continuous i) mem
  obtain ⟨t,b⟩ := h.basis i
  have co g a b : ↑(M g a b) = w.rho g i a b :=
    Matrix.ext_iff.mpr (e g).symm a b
  refine ⟨M,c,⟨t,fun g => ?_⟩,co⟩
  rw [FRep.toMatrix_apply,b]
  exact Matrix.ext fun a b => congrArg j.loc (co g a b).symm

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

lemma print_factory (stock : Stock K)
    (wet : ∀ {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
      {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S},
      d.Basic → ∃ h : Water ι, ∀ᶠ u in h.flow, Wet d u) :
    PrintFactory K := by
  constructor
  intro ℓ inst ι S d P hd slots A fA
  obtain ⟨h,wh⟩ := wet hd
  choose E fd k s q hs dev using fun i => (slots i).develop (n := d.size i) rfl
  have ef : ∀ᶠ u in h.flow, ∀ i, (E i : Set _) ⊆ range u.2.num :=
    eventually_all.mpr fun i => h.field (E i)
  have af : ∀ᶠ u in h.flow, A ⊆ range u.2.loc :=
    ((eventually_all_finite fA).mpr (fun x _ => h.loc x)).mono fun _ p _ ha => p _ ha
  obtain ⟨⟨D,j⟩,wm,ac,ec⟩ := (wh.and (af.and ef)).exists
  refine ⟨D,j.loc,j.res,j.isometry,ac,fun w hw m hm F bad O => ?_⟩
  obtain ⟨G,desc⟩ := descend_lc (hd.lc_x.prodMk (hd.lc_y.prodMk hm.lc))
  choose M c models co using model j w hw
  let mask := GField.fixed S hd.normal
  have mask' : mask.U = S := GField.U_fixed ..
  let safe := (bad : Set _)ᶜ ∩ ⋂ i, s i
  have sf : safe ∈ cofinite :=
    inter_mem (by simp [mem_cofinite]) (iInter_mem.mpr hs)
  obtain ⟨q₀,bq⟩ := (finite_range q).bddAbove
  obtain ⟨k₀,bk⟩ := (finite_range k).bddAbove
  obtain ⟨C,r,b,l,hit⟩ := stock.batch (fun i => ink (M i)) c
    (fun i => (models i).quiet (slots i))
    O mask GField.qi (F ⊔ G) mask' hue_qi sf 0 q₀
  simp only [zero_add] at hit
  have reads : C.Reads S := by rw [Reads,b.mask]; exact mask'
  choose τ pr va using fun i => dev i j (ec i) (models i) C reads b.realizes (hit i)
    (fun _ hp => mem_iInter.mp (b.good hp).2 i)
    (le_trans (bq (mem_range_self i)) l)
  let X : Print K d D := ⟨C,r,τ,k₀⟩
  refine ⟨X, {
    quality := b.quality, film := b.film,
    tint := fun i => va i _ (bk (mem_range_self i)),
    zero := fun i => (pr i).wt, mask := reads.mask, index := reads.index,
    cover := b.cover, desc := ?_, char := fun i => (pr i).char,
    red := ?_, cold := fun p g i => (wm w hw p g i).1,
    hot := fun p g i => (wm w hw p g i).2
  }, le_sup_left.trans b.extra,
    disjoint_left.mpr (fun _ hp => (b.good hp).1), b.realizes⟩
  · intro g g' e
    simpa only [Prod.mk.injEq] using desc _ (le_sup_right.trans b.extra) g g' e
  · intro i n g a b
    change Word.Red _ ((τ i).V n ((C.F n).proj g) a b)
    rw [(pr i).red, ← co]
    exact Word.red_mk _

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
