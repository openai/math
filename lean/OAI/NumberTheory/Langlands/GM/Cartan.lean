module

public import OAI.NumberTheory.Langlands.GM.Weight
public import OAI.NumberTheory.Langlands.GM.Label
public import OAI.NumberTheory.Langlands.GM.CutLie

/-!
# Perfect duality: diagonal tangent and the weights.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)


abbrev Ht : Type := Weight G →+ ℂ

def Shape.grade (s : Shape ι J) : J → Weight G := s.labels (eps G)

variable {G}

def dHt : Ht G →ₗ[ℂ] A where
  toFun z := diagonal (fun i => z (eps G i))
  map_add' _ _ := (diagonal_add ..).symm
  map_smul' c z := diagonal_smul c (fun i => z (eps G i))

lemma dHt_eq (z : Ht G) : dHt z = diagonal (fun i => z (eps G i)) := rfl

lemma Shape.da_dHt (s : Shape ι J) (z : Ht G) :
    s.da (dHt z) = diagonal (fun j => z (s.grade G j)) := by
  rw [dHt_eq, s.da_diagonal, s.labels_map]
  rfl

def htOf : Weight G →+ Ht G where
  toFun w := (Rat.castHom ℂ).toAddMonoidHom.comp (wdot w)
  map_zero' := AddMonoidHom.ext fun _ => by simp
  map_add' _ _ := AddMonoidHom.ext fun _ => by simp

lemma htOf_apply (w v : Weight G) : htOf w v = ↑(wdot w v) := rfl

lemma wt_ext_ht {w v : Weight G} (h : ∀ z : Ht G, z w = z v) : w = v := by
  apply wt_ext
  intro r
  rw [wdot_comm, wdot_comm v]
  exact_mod_cast show (↑(wdot r w) : ℂ) = ↑(wdot r v) from h (htOf r)

lemma dHt_of (w : Weight G) : dHt (htOf w) = diagonal (fun i => (w.val i : ℂ)) := by
  simp [dHt_eq, htOf_apply]

variable {s : Shape ι J}

lemma HasCut.tangent_htOf (h : HasCut G) (w : Weight G) : Tangent G (dHt (htOf w)) := by
  rw [dHt_of]
  refine Submodule.span_induction (p := fun r _ => Tangent G
    (diagonal (fun i => (r i : ℂ)))) ?_ ?_ ?_ ?_ (mem_qCartan w)
  · exact fun _ ha => ha
  · convert tangent_zero G using 1; simp
  · intro r s _ _ hr hs
    convert h.add hr hs using 1
    simp [← diagonal_add]
  · intro c r _ hr
    convert hr.smul ↑c using 1
    rw [← diagonal_smul]; congr; funext; simp

lemma Shape.Fixed.labels_zero {d} {x : J → ℂ} (h : s.Fixed G x)
    (hT : Tangent G (diagonal d)) {j} (hx : x j ≠ 0) :
    s.labels d j = 0 := by
  have e := h.infinitesimal hT
  rw [Shape.da_diagonal] at e
  simpa [mulVec_diagonal, hx] using congrFun e j

lemma CutsOut.tangent_diag (h : CutsOut G s) (d)
    (hd : ∀ x, s.Fixed G x → ∀ j, x j ≠ 0 → s.labels d j = 0) :
    Tangent G (diagonal d) := by
  refine h.tangent fun x hx => ?_
  rw [Shape.da_diagonal]
  funext j
  by_cases hv : x j = 0
  · simp [mulVec_diagonal, hv]
  · simp [mulVec_diagonal, hd x hx j hv]

lemma Shape.Fixed.grade_zero (hc : HasCut G) {x : J → ℂ} (h : s.Fixed G x) {j}
    (hx : x j ≠ 0) : s.grade G j = 0 := by
  by_contra hn
  have := h.labels_zero (hc.tangent_htOf (s.grade G j)) hx
  rw [s.labels_map] at this
  change (↑(wdot (s.grade G j) (s.grade G j)) : ℂ) = 0 at this
  exact (wdot_pos hn).ne' (by exact_mod_cast this)

lemma HasCut.tangent_ht (h : HasCut G) (z : Ht G) : Tangent G (dHt z) := by
  obtain ⟨_,_,_,t,ht⟩ := id h
  refine ht.tangent_diag _ fun x hx j hj => ?_
  simp only [t.labels_map]
  rw [← Shape.grade, hx.grade_zero h hj, map_zero]

lemma HasCut.tangent_diag_map (h : HasCut G) {d} (hd : Tangent G (diagonal d)) (f : ℂ →+ ℂ) :
    Tangent G (diagonal (fun i => f (d i))) := by
  obtain ⟨_,_,_,t,ht⟩ := h
  refine ht.tangent_diag _ fun x hx j hj => ?_
  simp only [t.labels_map, hx.labels_zero hd hj, map_zero]

/-- Extract the functional of a diagonal matrix. -/
def htDiag (G : Subgroup (Aˣ)) (d : ι → ℂ) : Ht G where
  toFun w := ∑ i, w.val i • d i
  map_zero' := by simp
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]

lemma HasCut.htDiag_eps (h : HasCut G) {d} (hd : Tangent G (diagonal d)) (i) :
    htDiag G d (eps G i) = d i := by
  let b := Module.Free.chooseBasis ℚ ℂ
  refine b.ext_elem fun k => ?_
  let f := b.coord k
  have hf : (fun j => f (d j)) ∈ qCartan G :=
    Submodule.subset_span (h.tangent_diag_map hd ((Rat.castHom ℂ).toAddMonoidHom.comp
      f.toAddMonoidHom))
  change f (∑ j, (eps G i).val j • d j) = f (d i)
  simp only [map_sum, map_smul, val_eps]
  exact (dotProduct_comm _ _).trans (dot_projCoord G i hf)

lemma dHt_injective : Function.Injective (dHt (G := G)) := by
  intro z z' e
  exact ext_eps fun i => by simpa [dHt_eq] using congrArg (fun X => X i i) e

lemma HasCut.dHt_diag (h : HasCut G) {X} (hx : Tangent G X) (hd : X.IsDiag) :
    dHt (htDiag G X.diag) = X := by
  have := h.htDiag_eps (d := X.diag) (by rwa [hd.diagonal_diag])
  rw [dHt_eq, funext this, hd.diagonal_diag]

lemma HasCut.exists_ht (h : HasCut G) {X} (hx : Tangent G X) (hd : X.IsDiag) :
    ∃ z : Ht G, dHt z = X := ⟨_, h.dHt_diag hx hd⟩
