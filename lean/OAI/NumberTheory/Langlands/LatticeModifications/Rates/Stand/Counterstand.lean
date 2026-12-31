module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Stand
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.HomePricing

/-!
# Two-lattice stand with a second quotient

A generic pruning can be enacted after the pricing join: always
take a saturated quotient in its own wire.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open scoped Ac

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C]
  [Measured C] [LengthComplete C]

variable {P : FG C} {L : LForm P} {B D : FB C} {x y : L.Cell}
variable {c : ℝ} {a : Portrait x B} {b : Portrait y D}

namespace Stand

structure After (w : Stand a b c) (k : Sb P) where
  N : FB C
  out : Mor w.N N
  strict : out.StrictEpi
  ker : ((gen C).map out).ker = w.plate.iso.hom.pull k

instance (w : Stand a b c) (k : Sb P) : Nonempty (w.After k) :=
  let ⟨_,_,h,g⟩ := exists_strict (w.plate.iso.hom.pull k)
  ⟨_,_,h,g⟩

namespace After

open CategoryTheory.Langlands

variable {w : Stand a b c} {k : Sb P} (q : w.After k)

lemma ker_left : ((gen C).map (w.left ≫ₐ q.out)).ker = a.iso.hom.pull k := by
  rw [AF.map_seq,Mor.ker_seq,q.ker, ← Mor.seq_pull,left,Portrait.gen_inc]


variable [ResidueKit.{0}] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]

lemma mass : rk (((res C).map q.out).ker) = rk k := by
  have h := (len _).ker_add_rk ((res C).map q.out)
  have g := (len _).ker_add_rk ((gen C).map q.out)
  rw [← Sb.rk_eq,Length.rk_epic _ q.strict.res,len_res,len_res] at h
  rw [Length.rk_epic _ q.strict.gen,len_gen,len_gen,q.ker,
    ← (len _).sb_push_monic w.plate.iso.hom_monic,w.plate.iso.hom_epic.push_pull,
    ← Sb.rk_eq] at g
  linarith

lemma right_kill : b.face k ≤ ((res C).map (w.right ≫ₐ q.out)).ker := by
  obtain ⟨_,i,_,g,h⟩ := b.face_spec k
  have v : i ≫ₐ (w.right ≫ₐ q.out) = 0 := by
    apply gen_faithful
    rw [AF.map_zero,AF.map_seq,AF.map_seq, ← Mor.range_le_ker_iff,Mor.ker_seq,q.ker,
      ← Mor.seq_pull,right,Portrait.gen_inc, ← Mor.push_le_iff,
      ← Mor.range_seq,Portrait.shift_hom, ← Mor.seq_assoc,
      ← tauIso_inv_nat,(tauIso ..).inv_epic.range_seq]
    exact g.le
  rw [h,Mor.range_le_ker_iff, ← AF.map_seq,v,AF.map_zero]


theorem reserve (s : Sb P) :
    rk s ≤ rk (((res C).map (w.right ≫ₐ q.out)).push (b.face s)) +
      (rk (b.face s ⊓ b.face k) +
        rk ((b.face s ⊔ b.face k) ⊓ (b.resid.log x).ge (-c))) := by
  let z := b.face s ⊔ b.face k
  have g := (len _).sb_push_add ((res C).map w.right) z
  have h := (len _).sb_push_add ((res C).map q.out) (((res C).map w.right).push z)
  simp only [← Sb.rk_eq] at g h
  have e := ((res C).map (w.right ≫ₐ q.out)).push_mono q.right_kill
  rw [Mor.push_ker,le_bot_iff] at e
  nth_rw 1 [← Mor.seq_push, ← AF.map_seq, Mor.push_sup, e, sup_bot_eq] at h
  have hlo := rk_mono (inf_le_right (a:=((res C).map w.right).push z)
    (b:=((res C).map q.out).ker))
  rw [q.mass] at hlo
  linarith only [g,h,hlo,rk_sup_add_rk_inf (b.face s) (b.face k),
    rk_mono (inf_le_inf (le_refl z) w.right_ker), b.rk_face s,b.rk_face k]

end After
end Stand
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
