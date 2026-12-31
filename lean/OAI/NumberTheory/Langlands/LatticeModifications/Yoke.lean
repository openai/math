module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Cameo
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Film
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-! Unstake through the tensor unit. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac

namespace Socket

variable {B : Bench} (s : Socket B)

theorem unstake_left (X : B.N) (p : Sb (s.eye.eval X)) :
    (s.eye.eval.map (tLUnit X).hom).push (s.lcyl (tUnit _) p) = p := by
  rw [lcyl_eq, ← Mor.seq_push, ← AF.map_seq]
  have : (tBraid X (tUnit _)).hom ≫ₐ (tLUnit _).hom = (tRUnit _).hom := by strings
  rw [this]
  exact s.port.ten.cyl_unit _

end Socket

namespace Coat.Film
variable {b : Bench} {H : Heart} {e : b.Eye H} {d : Medium b.A} {D : Heart}
variable (v : Film e d D)

def unseat (X : b.N) : IsoA (v.v (tUnit b.N ⊗ₒ X)) (v.v X) where
  hom := v.sp (b.F.map (tLUnit X).hom)
  inv := v.sp (b.F.map (tLUnit X).inv)
  hom_inv := by rw [← v.seq (d.lunit X) (d.lunit_inv X), ← AF.map_seq]; simp; exact v.id _
  inv_hom := by rw [← v.seq (d.lunit_inv X) (d.lunit X), ← AF.map_seq]; simp; exact v.id _


theorem unseat_wash (X : b.N) (p : Sb (e.eval (tUnit b.N ⊗ₒ X))) :
    (v.unseat X).hom.push (v.wash _ p) =
      v.wash X ((e.eval.map (tLUnit X).hom).push p) := by
  refine le_antisymm (v.follows (d.lunit X) p) ?_
  have h : (v.unseat X).inv.push
      (v.wash X ((e.eval.map (tLUnit X).hom).push p)) ≤
      v.wash _ p :=
    (v.follows (d.lunit_inv X)).inc (by
      change (e.eval.map (tLUnit X).inv).push _ ≤ _
      rw [← Mor.seq_push, ← AF.map_seq]
      simp)
  apply (v.unseat X).hom.push_mono h |>.trans' ?_
  rw [← Mor.seq_push]
  simp

end Coat.Film

namespace Coat.Film
variable {b : Bench} {H : Heart} {e : b.Eye H} {d : Medium b.A} {D : Heart}
variable (v : Film e d D)

variable {x y : Mount e} {a a' : b.Arr x.wire y.wire}

theorem clears {f} (hx : d.ok a) (hx' : d.ok a')
    (s : x.Fits y a f) (s' : x.Fits y a' f) (P Q) :
    (v.sp a - v.sp a').push (v.wash _ (x.q.pull P)) ≤ v.wash _ (y.q.pull Q) := by
  have ok : d.ok (a - a') := by rw [sub_eq_add_neg]; exact d.add hx (d.neg hx')
  rw [← show v.sp (a-a') = v.sp a - v.sp a' from
    eq_sub_iff_add_eq.mpr (by rw [← v.add ok hx', sub_add_cancel])]
  apply (v.follows ok).inc
  have z : x.q.Square y.q (e.map (a - a')) 0 := by
    have l := Sq.Square.add s (Sq.Square.neg s')
    rw [add_neg_cancel] at l
    rwa [sub_eq_add_neg,Bench.Eye.map_add, Bench.Eye.map_neg]
  calc
    _ ≤ _ := le_sup_left
    _ = _ := (z.pull_push P).symm
    _ ≤ _ := y.q.pull_mono (by simp)

section
variable {C : Ac} [Abel C] [Measured C]
variable {X Y : C}

theorem gap_iso (i : IsoA X Y) (P Q) :
    gap (i.hom.push P) (i.hom.push Q) = gap P Q := by
  refine le_antisymm (i.hom.gap_push ..) ?_
  exact le_trans (by rw [← Mor.seq_push, ← Mor.seq_push]; simp) (i.inv.gap_push ..)

theorem gap_clear (u u' : Mor X Y) (P Q) (h : (u - u').push P ≤ Q) :
    gap (u.push P) Q = gap (u'.push P) Q := by
  have e : u.push P ⊔ Q = u'.push P ⊔ Q := by
    apply le_antisymm <;> refine sup_le ?_ le_sup_right
    · intro _ ⟨z,hz,e⟩
      subst_vars
      exact Sb.mem_sup.mpr ⟨u' z,⟨_,hz,rfl⟩,_,h ⟨_,hz,rfl⟩,by simp⟩
    · intro _ ⟨z,hz,e⟩
      subst_vars
      exact Sb.mem_sup.mpr ⟨u z,⟨_,hz,rfl⟩,_,
        Q.neg_mem (h ⟨_,hz,rfl⟩),by simp⟩
  rw [gap_eq,e,←gap_eq]

end

theorem gap_choice {f} (hx : d.ok a) (hx' : d.ok a')
    (s : x.Fits y a f) (s' : x.Fits y a' f) (P Q) :
    let high := v.wash _ (x.q.pull P)
    let low := v.wash _ (y.q.pull Q)
    gap ((v.sp a).push high) low = gap ((v.sp a').push high) low :=
  gap_clear _ _ _ _ (v.clears hx hx' s s' _ _)

end Coat.Film
end OAI.NumberTheory.Langlands.LatticeModifications
