module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.LayerCert
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Common
import OAI.NumberTheory.Transcendence.Groups.Motion.Power
import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates
import OAI.NumberTheory.Transcendence.Shared.EffectiveNull.Elimination

/-! # Using low-degree density in criteria of Layer

To prolong adjoint stability and commutation modulo a subspace,
it suffices to have density at degrees 2 and 2B respectively.

We provide this density from the representation in characteristic zero,
including for the finite-index depth images we need.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Layer

open Matrix Groups Arith.Local

variable {n : Type} [DecidableEq n] [Fintype n]

variable {k : Type} [Field k] {S T : Set (GL n k)} {b e B : ℕ}
    {L W : Submodule k (Matrix n n k)}

@[expose] public def DenseAt (S T : Set (GL n k)) (b : ℕ) : Prop :=
  ∀ f : Eqn n k, f.totalDegree ≤ b →
    (∀ x ∈ S, atGL f x = 0) → ∀ x ∈ T, atGL f x = 0

namespace DenseAt

open EffectiveNull

def Poly (b : ℕ) (v : GL n k → Matrix n n k) : Prop :=
  ∀ i j, DegreeLE glEntries b (fun x ↦ v x i j)

variable {u v : GL n k → Matrix n n k}

lemma const (U : Matrix n n k) : Poly b (fun _ ↦ U) :=
  fun _ _ ↦ degreeLE_const _

lemma Poly.sub (hu : Poly b u) (hv : Poly b v) : Poly b (fun x ↦ u x - v x) :=
  fun i j ↦ (hu i j).sub (hv i j)

lemma Poly.mul (hu : Poly b u) (hv : Poly e v) : Poly (b+e) (fun x ↦ u x * v x) := by
  intro i j
  simp_rw [Matrix.mul_apply]
  exact DegreeLE.sum (fun l ↦ (hu i l).mul (hv l j)) _

lemma Poly.adjoint (hu : Poly b u) : Poly (2+b) (fun x ↦ adj x (u x)) := by
  rw [show 2+b = 1+b+1 by omega]
  simp_rw [adj_apply]
  exact Poly.mul (Poly.mul (fun i j ↦ degreeLE_coord (false,i,j)) hu)
    (fun i j ↦ degreeLE_coord (true,i,j))

lemma Poly.adjoint_const (hu : Poly b u) (g : GL n k) : Poly b (fun x ↦ adj g (u x)) := by
  rw [show b = 0+b+0 by omega]
  simp_rw [adj_apply]
  exact ((const _).mul hu).mul (const _)

lemma adjoint_pow (U : Matrix n n k) : Poly (2*B) (fun x ↦ adj (x^B) U) := by
  induction B with
  | zero => simpa using (const (b := 0) U)
  | succ B ih =>
    rw [show 2 * (B+1) = 2+2*B by omega]
    simpa only [pow_succ', map_mul, Module.End.mul_apply] using ih.adjoint

lemma Poly.apply_dual (hu : Poly b u) (ℓ : Module.Dual k (Matrix n n k)) :
    DegreeLE glEntries b (fun x ↦ ℓ (u x)) := by
  apply DegreeLE.congr (f := fun x ↦ ∑ i, ∑ j, u x i j * ℓ (single i j 1))
  · exact DegreeLE.sum (fun i ↦ DegreeLE.sum (fun j ↦ (hu i j).mul_const _) _) _
  · intro x
    simp_rw [← smul_eq_mul]
    simp only [← map_smul, smul_single, smul_eq_mul _ (1 : k), mul_one,
      ← map_sum, ← Matrix.matrix_eq_sum_single]

lemma extend (hd : DenseAt S T b) (hu : Poly b u) (hs : ∀ x ∈ S, u x ∈ W) :
    ∀ x ∈ T, u x ∈ W := by
  intro x hx
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := W),
    Submodule.mem_dualCoannihilator]
  intro ℓ hℓ
  obtain ⟨f,hf,he⟩ := degreeLE_iff.mp (hu.apply_dual ℓ)
  have e (y) : atGL f y = ℓ (u y) := by simpa [atGL] using he y
  rw [← e]
  exact hd f hf (fun y hy ↦ (e y).trans
    ((Submodule.mem_dualAnnihilator ℓ).mp hℓ _ (hs y hy))) x hx

public lemma mono (hd : DenseAt S T b) (hle : e ≤ b) : DenseAt S T e :=
  fun _ hf ↦ hd _ (hf.trans hle)

public lemma stable (hd : DenseAt S T 2) (hs : Stable S W) : Stable T W :=
  fun x hx U hU ↦ hd.extend ((const (b := 0) U).adjoint) (fun y hy ↦ hs y hy U hU) x hx

public lemma powers (hd : DenseAt S T (2*B)) (hs : PowersCommute B S L W) :
    PowersCommute B T L W := by
  simp only [PowersCommute, map_mul, Module.End.mul_apply] at hs ⊢
  intro x hx y hy U hU
  refine hd.extend ((adjoint_pow _).sub ((adjoint_pow U).adjoint_const _)) ?_ x hx
  exact fun z hz ↦ hd.extend (((adjoint_pow U).adjoint_const _).sub (adjoint_pow _))
    (fun t ht ↦ hs z hz t ht U hU) y hy

/-! ## Sources of density -/

variable {G : Model n} {K : IntermediateField ℚ ℂ}
    {ρ : GK K →* GL n ZHat} {p : Nat.Primes}

public lemma of_RB (h : RB G ρ p b) : DenseAt (redRep ρ p).range (G.pts (kbar p)) b :=
  fun f hf hs ↦ h f hf fun g ↦ hs _ ⟨g,rfl⟩

public lemma of_depth (hg : G.Good) (h : IsRep G ρ) (p : Nat.Primes) (a b : ℕ) :
    DenseAt (((localRep ρ p).range ⊓ depth p n a).map
      (GeneralLinearGroup.map (Zp_Qpbar p))) (G.pts (Qpbar p)) b := by
  let d := (depth p n a).index
  have hc : G.pts ℂ ⊆ zClosure (Set.range (fun g ↦ (realize ρ p g)^d)) := by
    have hcon : ZConnected (G.group ℂ : Set (GL n ℂ)) :=
      hg.isGroup.coe.symm ▸ hg.connected
    rw [← hg.isGroup.coe]
    refine (hcon.subset_zClosure_image_pow (n := d) (Subgroup.finiteIndex_iff.mp inferInstance)).trans
      (zClosure_minimal ?_ zClosed_zClosure)
    rw [hg.isGroup.coe, ← h.dense p, Set.image_subset_iff]
    apply (regular_id'.pow d).mapsTo_zClosure
    rintro _ ⟨g,rfl⟩
    exact ⟨g,rfl⟩
  intro f _ hs x hx
  have hr (F : Eqn n ℂ) : Regular (atGL F) := by
    apply regular_GL_iff.mpr
    exact ⟨F,fun _ ↦ rfl⟩
  apply (stdEmbBar p).injective
  rw [map_zero, ← atGL_map]
  refine (hc.trans (zClosure_minimal ?_ (hr (MvPolynomial.map (stdEmbBar p) f)).zClosed_eq_zero))
    (G.map_mem _ hx)
  rintro _ ⟨g,rfl⟩
  rw [Set.mem_ofPred]
  beta_reduce
  rw [← stdEmb_localRep, ← map_pow, ← stdEmbBar_Zp_Qpbar,
    GeneralLinearGroup.map_comp, MonoidHom.comp_apply, atGL_map]
  rw [hs _ ⟨_, ⟨(localRep ρ p).range.pow_mem ⟨g,rfl⟩ _, Subgroup.pow_index_mem _ _⟩, rfl⟩, map_zero]

end DenseAt
end OAI.NumberTheory.Transcendence.MumfordTate.J.Layer
