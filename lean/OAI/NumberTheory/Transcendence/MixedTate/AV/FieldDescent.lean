module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Dual
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation

/-!
# Descent of division points

For any commutative algebraic group and any field extension L/k in
characteristic zero with k algebraically closed, if positive n times an L-point
descends to k then so does the point. By differentiating with derivations
of L over k.
-/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry DualNumber

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {k L : Type} [Field k] [Field L] (G : AGp S)
  {s : S.pt k} {t : S.pt L}

lemma map_field_injective (i : k →+* L) (h : s.map i = t) :
    Function.Injective (G.map i h) :=
  fun _ _ e => pt.ext (Scheme.pt.map_field_injective i (congrArg pt.val e))

section

variable [Algebra k L] (h : s.map (algebraMap k L) = t)

private lemma exists_prolong (D : Derivation k L L) :
    ∃ ι : L →+* L[ε],
      (red L).comp ι = .id L ∧
      ι.comp (algebraMap k L) = (algebraMap L L[ε]).comp (algebraMap k L) ∧
      ∀ x, (ι x).snd = D x := by
  let ι : L →+* L[ε] :=
    { toFun := fun x => ⟨x, D x⟩
      map_add' := fun x y => TrivSqZeroExt.ext rfl (map_add D x y)
      map_mul' := fun x y => TrivSqZeroExt.ext rfl (by
        change D (x * y) = x * D y + D x * y
        simp [D.leibniz, smul_eq_mul, mul_comm])
      map_zero' := TrivSqZeroExt.ext rfl (map_zero D)
      map_one' := TrivSqZeroExt.ext rfl D.map_one_eq_zero }
  refine ⟨ι, RingHom.ext (fun _ => rfl), RingHom.ext (fun x => ?_), fun _ => rfl⟩
  exact TrivSqZeroExt.ext rfl (D.map_algebraMap x)

variable {G} {H : AGp S}

lemma eval_algebraic_of_d_injective [CharZero L]
    (f : G ⟶ H) (hf : Function.Injective (f.d t))
    (x : G.pt t) (b : H.pt s) (hx : f.pt _ x = H.map _ h b)
    (r : G.alg.X.Raw) : IsAlgebraic k (x.val.eval r) := by
  rw [FieldDerivation.isAlgebraic_iff_deriv_zero]
  intro D
  obtain ⟨ι, redι, comp, snd⟩ := exists_prolong D
  have ht : t.map ι = thick t := by
    rw [← h, Scheme.pt.map_map, comp, ← Scheme.pt.map_map]
  let y := G.map _ ht x
  have redy : G.redDual t y = x := by
    rw [redDual, map_map, map_congr (h' := t.map_id) redι, map_id]
  have fpty : f.pt _ y = H.liftDual t (f.pt t x) := by
    rw [f.naturality, hx, liftDual, map_map, map_map]
    exact DFunLike.congr_fun (map_congr comp) b
  have dly : G.dlog t y = 0 := hf (by rw [← dlog_pt, fpty, dlog_liftDual, map_zero])
  have ye : y = G.liftDual _ x := by
    rw [← sub_eq_zero, ← redy, ← dualPt_dlog, dly, dualPt_zero]
  have : ι (x.val.eval r) = algebraMap L L[ε] (x.val.eval r) := by
    rw [← Scheme.pt.eval_map, ← Scheme.pt.eval_map]
    dsimp [y] at ye
    rw [← G.val_map ι ht, ye, val_liftDual]
  rw [← snd, this]
  rfl

end

variable {G} {H : AGp S} [CharZero k] [IsAlgClosed k]

theorem exists_map_of_d_injective (i : k →+* L) (h : s.map i = t)
    (f : G ⟶ H) (hf : Function.Injective (f.d t))
    (x : G.pt t) (b : H.pt s) (hx : f.pt _ x = H.map i h b) :
    ∃ y, G.map i h y = x := by
  let := i.toAlgebra
  have : CharZero L := charZero_of_injective_ringHom i.injective
  have sub : Set.range x.val.eval ⊆ Set.range i := by
    rintro _ ⟨r, rfl⟩
    have alg : x.val.eval r ∈ algebraicClosure k L :=
      mem_algebraicClosure_iff.mpr (eval_algebraic_of_d_injective h f hf x b hx r)
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k L)] at alg
    exact alg
  obtain ⟨y, hy⟩ := (Scheme.pt.exists_map_field_iff ..).mpr sub
  have base : G.alg.π.pt y = s := Scheme.pt.map_field_injective i (by
    beta_reduce
    rw [← Scheme.pt.pt_map, hy, x.property, h])
  exact ⟨G.mkPt y base, pt.ext hy⟩

theorem exists_map_of_division {n : ℕ} [NeZero n]
    (i : k →+* L) (h : s.map i = t)
    (x : G.pt t) (b : G.pt s) (hx : n • x = G.map i h b) :
    ∃ y, G.map i h y = x := by
  have : CharZero L := charZero_of_injective_ringHom i.injective
  apply exists_map_of_d_injective i h (n • 𝟙 G) _ x b
  · simpa
  · intro v w e
    simp at e
    rw [← Nat.cast_smul_eq_nsmul L, ← Nat.cast_smul_eq_nsmul L] at e
    exact smul_right_injective _ (Nat.cast_ne_zero.mpr (NeZero.ne n)) e

end OAI.NumberTheory.Transcendence.AGp
