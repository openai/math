module

public import OAI.NumberTheory.Langlands.TensorSq
public import OAI.NumberTheory.Langlands.Sb.SbPair
public import OAI.NumberTheory.Langlands.DegreeTensorDefs
import OAI.NumberTheory.Langlands.IndepPair.DegreeReverseSlice
import OAI.NumberTheory.Langlands.ReverseCongr
import OAI.NumberTheory.Langlands.Sq.SqLength
import OAI.NumberTheory.Langlands.ScoreCost
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Descending reverse criteria along rational intervals
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Sq

open CategoryTheory.Langlands

open scoped Ac
universe u

variable {C : Ac} [Abel C] {X X' Y Y' : C}

/-- Cylinder pullback in the other direction. -/
public theorem tensor_pull_lcyl [Tensor C] [TensorExact C] (q : Sq X X') (r : Sq Y Y')
    (U : Sb Y') :
    (q.tensor r).pull ((⊤ : Sb X').tensor U) =
      q.hi.tensor (r.pull U) ⊔ q.lo.tensor r.hi := by
  rw [← Sb.braid_push_tensor U _, ← (r.square_braid q).push_pull_iso,
    tensor_pull_cyl, Mor.push_sup, Sb.braid_push_tensor, Sb.braid_push_tensor]
  rw [tBraid_inv, tBraid_inv]
  exact q.square_braid r

private def equiv (q : Sq X X') {a b : Sb X} (h : a ≤ b)
    (ha : q.lo = a) (hb : q.hi = b) : Sb X' ≃o RankIcc h where
  toFun U := ⟨q.pull U, ha ▸ q.lo_le_pull U, hb ▸ q.pull_le_hi U⟩
  invFun U := q.push U.val
  left_inv := q.push_pull
  right_inv U :=
    RankIcc.ext (q.pull_push_of_mem (ha.le.trans U.lower) (U.upper.trans hb.ge))
  map_rel_iff' := q.pull_le_pull

variable [Measured C] [LengthComplete C] {D : Degree (Sb X)} {D' : Degree (Sb X')}

private theorem correspond (q : Sq X X') {a b : Sb X} (h : a ≤ b)
    (ha : q.lo = a) (hb : q.hi = b)
    (hl : D a ≠ ⊥) (hr : D b ≠ ⊥)
    (hd : ∀ U, D (q.pull U) = D q.lo + D' U) :
    D'.Correspond (D.slice h hl hr) (q.equiv h ha hb) where
  rank U := by
    change rk (q.pull U) - rk a = _
    rw [rk_pull, ha, add_sub_cancel_right]
  degree U := by
    rw [Degree.slice_apply]
    change D (q.pull U) - _ = _
    rw [hd, ha, add_comm, ← D.coe_of_ne_bot hl, EReal.add_sub_cancel_right]

variable [Tensor C] [TensorMeasured C]
  {E : Degree (Sb Y)}
  {H : Degree (Sb (X ⊗ₒ Y))}
  {H' : Degree (Sb (X' ⊗ₒ Y))}

/-- Descend a reverse criterion along a rational interval on the left. -/
public theorem reverse_left (q : Sq X X')
    (h : (Sb.pair X Y).Reverse D E H)
    (hl : D q.lo ≠ ⊥) (hr : D q.hi ≠ ⊥)
    (hd : ∀ U, D (q.pull U) = D q.lo + D' U)
    (hh : ∀ U, H ((q.tensor (refl Y)).pull U) = H (q.tensor (refl Y)).lo + H' U) :
    (Sb.pair X' Y).Reverse D' E H' := by
  let r := q.tensor (refl Y)
  have ha : r.lo = (Sb.pair X Y).left q.lo := by
    unfold r
    rw [tensor_lo, refl_lo, refl_hi, Sb.tensor_top, Sb.tensor_bot, sup_bot_eq,
      Sb.pair_left]
  have hb : r.hi = (Sb.pair X Y).left q.hi := by
    unfold r
    rw [tensor_hi, refl_hi, Sb.tensor_top, Sb.pair_left]
  let e := q.equiv q.lo_le_hi rfl rfl
  let f := r.equiv ((Sb.pair X Y).left_mono q.lo_le_hi) ha hb
  refine (h.sliceLeft _ hl hr).congr (e := e.symm) (f := OrderIso.refl _) (g := f.symm)
    (q.correspond q.lo_le_hi rfl rfl hl hr hd).symm
    ⟨fun _ => rfl, fun _ => rfl⟩ (r.correspond _ ha hb _ _ hh).symm ?_ ?_
  · intro a
    obtain ⟨a,rfl⟩ := e.surjective a
    apply f.injective
    rw [e.symm_apply_apply, f.apply_symm_apply]
    apply RankIcc.ext
    rw [IndepPair.val_left_sliceLeft]
    change (tRight Y).sub (q.pull a) = (q.tensor (refl Y)).pull ((tRight Y).sub a)
    rw [← Sb.tensor_top, ← Sb.tensor_top, tensor_pull_cyl, refl_lo, refl_hi,
      Sb.tensor_bot, sup_bot_eq]
  · intro b
    apply f.injective
    rw [f.apply_symm_apply]
    apply RankIcc.ext
    rw [IndepPair.val_right_sliceLeft, Sb.pair_rect]
    change q.hi.tensor b ⊔ (tRight Y).sub q.lo = (q.tensor (refl Y)).pull ((tLeft X').sub b)
    rw [← Sb.tensor_top, ← Sb.top_tensor, tensor_pull_lcyl, refl_pull, refl_hi]

public theorem _root_.OAI.NumberTheory.Langlands.IndepPair.Reverse.braid (h : (Sb.pair X Y).Reverse D E H)
    {K : Degree (Sb (Y ⊗ₒ X))}
    (hk : ∀ U, K ((tBraid X Y).hom.push U) = H U) :
    (Sb.pair Y X).Reverse E D K := by
  have hr : H.Correspond K (tBraid X Y).sub :=
    ⟨(len C).sb_push_monic (tBraid X Y).hom_monic, hk⟩
  refine h.swap.congr (e := OrderIso.refl _) (f := OrderIso.refl _)
    ⟨fun _ => rfl, fun _ => rfl⟩ ⟨fun _ => rfl, fun _ => rfl⟩ hr ?_ ?_
  · intro a
    change (tBraid X Y).hom.push ((tLeft X).sub a) = (tRight X).sub a
    rw [← Sb.top_tensor, Sb.braid_push_tensor, Sb.tensor_top]
  · intro b
    change (tBraid X Y).hom.push ((tRight Y).sub b) = (tLeft Y).sub b
    rw [← Sb.tensor_top, Sb.braid_push_tensor, Sb.top_tensor]

end OAI.NumberTheory.Langlands.Sq
