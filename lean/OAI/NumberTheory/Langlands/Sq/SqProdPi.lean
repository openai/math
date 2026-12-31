module

public import OAI.NumberTheory.Langlands.Sq.SqSquare
public import OAI.NumberTheory.Langlands.BiproConcrete

/-! # Finite arrays of subquotients -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Sq

open scoped Ac
open bipro

variable {C : Ac} [Abel C]

section
variable {X Y X' Y' : C} {q : Sq X Y} {r : Sq X' Y'}
  {f : Mor X X'} {g : Mor Y Y'}

theorem Square.nsmul (h : q.Square r f g) (n : ℕ) : q.Square r (n • f) (n • g) := by
  induction n with
  | zero => simpa only [zero_nsmul] using q.square_zero r
  | succ n ih => simpa only [succ_nsmul] using ih.add h

theorem Square.zsmul (h : q.Square r f g) (n : ℤ) : q.Square r (n • f) (n • g) := by
  cases n with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using h.nsmul k
  | negSucc k => simpa only [negSucc_zsmul] using (h.nsmul (k+1)).neg

theorem square_sum {ι : Type*} (s : Finset ι)
    {f : ι → Mor X X'} {g : ι → Mor Y Y'} (h : ∀ i, q.Square r (f i) (g i)) :
    q.Square r (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using q.square_zero r
  | insert i _ hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

end

variable {ι κ : Type*} [Finite ι] [Finite κ]
  {X Y : ι → C} {X' Y' : κ → C} (q : ∀ i, Sq (X i) (Y i))

def prodPi : Sq (bipro X) (bipro Y) :=
  span (bipro.map (fun i => (q i).hi.incl)) (bipro.map (fun i => (q i).proj))
    ((monic_map_iff _).mpr fun _ => Sb.incl_monic _)
    ((epic_map_iff _).mpr fun _ => proj_epic _)

theorem prodPi_has {x y} : (prodPi q).has x y ↔
    ∀ i, (q i).has (bipro.proj X i x) (bipro.proj Y i y) := by
  rw [prodPi, span_has]
  constructor
  · rintro ⟨z, rfl, rfl⟩ i
    rw [proj_map_apply, proj_map_apply]
    exact has_proj ..
  · intro h
    have K (i) : ∃ z, (q i).hi.incl z = bipro.proj X i x ∧ (q i).proj z = bipro.proj Y i y := by
      specialize h i
      rwa [← span_proj (q i), span_has] at h
    choose z hx hy using K
    exact ⟨tuple z, el_ext fun i => by rw [proj_map_apply, proj_tuple, hx],
      el_ext fun i => by rw [proj_map_apply, proj_tuple, hy]⟩

theorem prodPi_pull (S : ∀ i, Sb (Y i)) :
    (prodPi q).pull (Sb.prodPi S) = Sb.prodPi (fun i => (q i).pull (S i)) := by
  rw [prodPi, span_pull, pull_prodPi, push_prodPi]
  simp only [← pull_eq]

theorem prodPi_push (S : ∀ i, Sb (X i)) :
    (prodPi q).push (Sb.prodPi S) = Sb.prodPi (fun i => (q i).push (S i)) := by
  rw [prodPi, span_push, pull_prodPi, push_prodPi]
  simp only [← push_eq]

theorem prodPi_hi : (prodPi q).hi = Sb.prodPi (fun i => (q i).hi) := by
  simpa only [Sb.prodPi_top, pull_top] using prodPi_pull q (fun _ => ⊤)

theorem prodPi_lo : (prodPi q).lo = Sb.prodPi (fun i => (q i).lo) := by
  simpa only [Sb.prodPi_bot, pull_bot] using prodPi_pull q (fun _ => ⊥)

theorem prodPi_proj (i) : (prodPi q).Square (q i) (bipro.proj X i) (bipro.proj Y i) :=
  fun _ _ h => (prodPi_has q).mp h i

theorem prodPi_incl (i) : (q i).Square (prodPi q) (incl X i) (incl Y i) := by
  intro x y h
  rw [prodPi_has]
  intro j
  by_cases e : j = i
  · subst j
    simpa only [proj_incl_apply] using h
  · rw [proj_incl_apply_ne _ e, proj_incl_apply_ne _ e]
    exact has_zero _

variable {U V : C} (r : Sq U V)

theorem prodPi_lift {f : ∀ i, Mor U (X i)} {g : ∀ i, Mor V (Y i)}
    (h : ∀ i, r.Square (q i) (f i) (g i)) :
    r.Square (prodPi q) (lift f) (lift g) := by
  let := Fintype.ofFinite ι
  rw [lift_eq_sum, lift_eq_sum]
  exact square_sum _ fun i => (h i).seq (prodPi_incl q i)

theorem prodPi_desc {f : ∀ i, Mor (X i) U} {g : ∀ i, Mor (Y i) V}
    (h : ∀ i, (q i).Square r (f i) (g i)) :
    (prodPi q).Square r (desc f) (desc g) := by
  let := Fintype.ofFinite ι
  rw [desc_eq_sum, desc_eq_sum]
  exact square_sum _ fun i => (prodPi_proj q i).seq (h i)

theorem prodPi_matrix (r : ∀ j, Sq (X' j) (Y' j))
    {f : ∀ j i, Mor (X i) (X' j)} {g : ∀ j i, Mor (Y i) (Y' j)}
    (h : ∀ j i, (q i).Square (r j) (f j i) (g j i)) :
    (prodPi q).Square (prodPi r) (matrix f) (matrix g) :=
  prodPi_lift _ _ fun j => prodPi_desc _ _ (h j)

end OAI.NumberTheory.Langlands.Sq
