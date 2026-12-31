module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worksheet.Positive
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.WallCrop
import OAI.NumberTheory.Langlands.LatticeModifications.Worksheet.Algebra

/-!
# Vertical worksheet from model charges
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm

open AG

variable {R : Roster} {S : Shape R} {O : Layer S} (M : Farm O)

abbrev Cell := EPicR M.special.gd × VDivR M.param

def adjust : M.Cell →ₗ[ℝ] EPicR M.special.gd :=
  LinearMap.fst .. - M.cl.comp (LinearMap.snd ..)

lemma adjust_apply (a : M.Cell) : M.adjust a = a.1 - M.cl a.2 := rfl

variable {M}
namespace Crop

variable (C : Crop M) (t : ℝ)

/-- Energy difference (final minus initial). Treats model
`load` as the pure normalized charges, e.g. with degree
over factorial. Scalar unit `t` converts from vertical
coefficients into physical prices. -/
def delta (L : EPicR M.special.gd) (d e : VDivR M.param) : ℝ :=
  (∑ k ∈ Finset.range (C.dim + 1), ∑ i,
    t * (C.row i).eval (e-d) * C.mass
      (List.replicate (C.dim - k) (L - M.cl d) ++ List.replicate k (L - M.cl e)) i)
  / (C.dim + 1 : ℝ)

variable {C} {t}

namespace Honest
variable (h : C.Honest) (t : ℝ)

include h in
lemma ibp_adjust {f g : M.Cell} (hf : f.1 = 0) (hg : g.1 = 0) (l) :
    ∑ i, t * (C.row i).eval f.2 * C.mass (M.adjust g :: l) i =
      ∑ i, t * (C.row i).eval g.2 * C.mass (M.adjust f :: l) i := by
  simp only [adjust_apply,hf,hg,zero_sub,h.neg,mul_assoc,mul_neg,
    Finset.sum_neg_distrib,← Finset.mul_sum]
  rw [h.ibp]

/-- Worksheet with unit `t`. -/
def sheet (h : C.Honest) (t : ℝ) : Worksheet M.Cell C.ι where
  d := C.dim
  vert := LinearMap.ker (LinearMap.fst ..)
  eval i := t • ((C.row i).eval.comp (LinearMap.snd ..))
  cup xs := C.mass (xs.map M.adjust)
  vanishes hn := h.vanishes (by rwa [List.length_map])
  cup_perm hp := h.cup_perm (hp.map _)
  cup_add x y l i := by simp only [List.map_cons,map_add,h.cup_add]
  cup_smul s x l i := by simp only [List.map_cons,map_smul,h.cup_smul]
  ibp {f g} hf hg l := ibp_adjust h t (f := f) (g := g) hf hg _

lemma sheet_dim : (h.sheet t).d = C.dim := rfl

lemma sheet_vert {a} : a ∈ (h.sheet t).vert ↔ a.1 = 0 := Iff.rfl

lemma sheet_eval (i) (a) :
    (h.sheet t).eval i a = t * (C.row i).eval a.2 := rfl

lemma sheet_cup (xs) (i) :
    (h.sheet t).cup xs i = C.mass (xs.map M.adjust) i := rfl

lemma sheet_charge (a) (i) :
    (h.sheet t).charge a i = C.load (M.adjust a) i := by
  rw [Worksheet.charge,sheet_cup,List.map_replicate]
  rfl

lemma sheet_energy (L d e) :
    (h.sheet t).energy (L,d) (L,e) = C.delta t L d e := by
  simp only [Worksheet.energy,Worksheet.pay,sheet_cup,List.map_append,List.map_replicate]
  rfl

lemma sheet_positive :
    (h.sheet t).Positive {a | M.adjust a ∈ M.special.gd.weak} := by
  intro i xs hxs
  rw [sheet_cup]
  refine h.positive ?_ i
  intro x hx
  obtain ⟨_,hxin,rfl⟩ := List.mem_map.mp hx
  exact hxs _ hxin

lemma sheet_positiveAt (i) :
    (h.sheet t).PositiveAt {a | Mild (C.row i) (M.adjust a)} i := by
  intro xs hxs
  rw [sheet_cup]
  apply h.local_pos
  intro x hx
  obtain ⟨_,hxin,rfl⟩ := List.mem_map.mp hx
  exact hxs _ hxin

include h

lemma delta_self (L a) : C.delta t L a a = 0 :=
  (h.sheet_energy ..).symm.trans (Worksheet.energy_self ..)

lemma delta_trans (L a b c) : C.delta t L a b + C.delta t L b c = C.delta t L a c := by
  simp only [← h.sheet_energy]
  apply Worksheet.energy_trans <;> simp [sheet_vert]

lemma delta_scalar (L d) (x : ℝ) :
    C.delta t L d (d + x • VDivR.scalar _) = t * x * C.gross L := by
  let L' := L - M.cl d
  have hg : C.gross L' = C.gross L := by
    rw [show L' = L + M.cl (-d) by rw [map_neg,← sub_eq_add_neg]]
    exact h.gross_add_cl _ _
  have u : ∀ k ∈ Finset.range (C.dim+1), ∀ i,
      C.mass (List.replicate (C.dim-k) L' ++ List.replicate k L') i = C.load L' i := by
    intro k hk i
    rw [← List.replicate_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    rfl
  rw [← hg,delta]
  simp only [add_sub_cancel_left,map_add,map_smul]
  simp only [show M.cl (VDivR.scalar _) = 0 by simp,show ∀i, (C.row i).eval (VDivR.scalar _) = 1 by simp,
    smul_zero,add_zero,smul_eq_mul,mul_one]
  conv_lhs => lhs; rw [Finset.sum_congr rfl fun k hk =>
    Finset.sum_congr rfl fun i _ => congrArg (t*x * ·) (u k hk i)]
  simp only [← Finset.mul_sum, gross,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one]
  field_simp

end Honest

lemma scale_delta (C : Crop M) (s t L d e) :
    (C.scale s).delta t L d e = s * C.delta t L d e := by
  rw [delta,delta,← mul_div_assoc]
  change _ / (C.dim + 1 : ℝ) = _
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  change ∑ i : C.ι, _ = _
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ s _

end Crop
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm
