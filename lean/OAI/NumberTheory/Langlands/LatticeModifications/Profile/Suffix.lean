module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ahead

/-!
# Every suffix can be moved

Existence witness for applying rotation comparisons.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile

private def next (a b i : ℕ) := if i < a then b+i else i-a

private def shift {a b m n : ℕ} (h : m = a+b) (k : n = b+a) : Fin m ≃ Fin n where
  toFun i := ⟨next a b i, by unfold next; split <;> omega⟩
  invFun i := ⟨next b a i, by unfold next; split <;> omega⟩
  left_inv i := Fin.ext (by change next _ _ (next a b i) = _; unfold next; split_ifs <;> omega)
  right_inv i := Fin.ext (by change next _ _ (next b a i) = _; unfold next; split_ifs <;> omega)

private def turns (a i : ℕ) : ℤ := if i < a then 0 else 1

private lemma shift_rest {a b m n} (h : m = a+b) (k : n = b+a) (i : Fin m) :
    shift h k (rest i) = rest (shift h k i) := by
  apply Fin.ext
  simp only [rest,shift,Equiv.coe_fn_mk,next]
  split_ifs <;> omega

private lemma cycle {a b m n} (h : m = a+b) (k : n = b+a) (i : Fin m) :
    turns a i + wrap i = wrap (shift h k i) + turns a (rest i) := by
  simp only [rest,shift,wrap,Equiv.coe_fn_mk,next,turns]
  split_ifs <;> omega

variable {n : ℕ} {E : Type}

private lemma readout (θ : Equiv.Perm E) {s : List (Step n E)}
    (u v : List (Step n E)) (eq : s = u ++ v) (i : Fin s.length) :
    (v.map (·.map θ) ++ u).get
      (shift (show s.length = u.length+v.length by simp [eq]) (by simp) i) =
      (s.get i).map (θ ^ turns u.length i) := by
  subst s
  simp only [shift,Equiv.coe_fn_mk,next,List.get_eq_getElem, turns]
  split
  · rw [List.getElem_append_right (by simp), List.getElem_append_left (by assumption)]
    simp; rfl
  · have bound : i.val < u.length + v.length := by simpa using i.isLt
    rw [List.getElem_append_left (by rw [List.length_map]; omega),
      List.getElem_append_right (by omega)]
    simp

public theorem exists_wheel_ahead (P : Profile n E) (θ : Equiv.Perm E)
    (u v : List (Step n E)) (h : P.word = u ++ v) :
    ∃ r : P.Wheel θ, r.Ahead u v := by
  let r : P.Wheel θ :=
    { word := v.map (·.map θ) ++ u
      e := shift (show P.word.length = u.length+v.length by simp [h]) (by simp)
      k i := turns u.length i
      step := readout θ u v h
      e_rest := shift_rest _ _
      cocycle := cycle _ _ }
  refine ⟨r,h,rfl,fun i => ?_⟩
  simp only [r,shift,Equiv.coe_fn_mk,next,turns]
  split <;> exact ⟨rfl,rfl⟩

open Wall

public theorem exists_rotor_ahead {R : Roster} (S : Shape R)
    (u v : R.I → List (Step R.n R.E)) (h : ∀ i, (S.profile i).word = u i ++ v i) :
    ∃ r : S.Rotor, ∀ i, (r.wheel i).Ahead (u i) (v i) := by
  choose p q using fun i => (S.profile i).exists_wheel_ahead R.σ _ _ (h i)
  exact ⟨⟨p⟩,q⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Profile
