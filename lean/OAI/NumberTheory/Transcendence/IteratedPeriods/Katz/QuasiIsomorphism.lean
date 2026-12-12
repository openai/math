module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Katz.Connection

/-! # Quasi-isomorphism for a split extension -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Katz

open CategoryTheory

variable {ι J : Type} [SmallCategory J] {S : Sites.{0} J}

namespace SplitExtension

variable [Fintype ι] {A B K : Cx.{0}} {π : A ⟶ₖ B}
    {w : (i : ι) → {n m : ℤ} → n+1=m → (A.E n →+ A.E m)}
    {p : K ⟶ₖ B} {q : ι → (K ⟶ₖ B)}
    {ab : A ⟶ₖ K} {r : ι → (n : ℤ) → B.E n →+ K.E n}
    (s : SplitExtension π w p q ab r)
    {n m : ℤ}
include s

lemma lift_cycle (z : ι → B.E n) (c : K.Cycle (lift r z)) : lift r z = 0 := by
  have hz : ∀ i, B.d rfl (z i) = 0 := fun i => by
    rw [← s.q_lift z, (q i).comm,c.d_zero,map_zero]
  have hz' : z = 0 := (s.j_zero rfl z).mp (by
    rw [j,c.d_zero]
    simp [hz,lift])
  simp [hz',lift]

lemma chase (e : n+1=m) (x) (hx : p.f m x = 0) (c : K.Cycle x) :
    ∃ y, p.f n y = 0 ∧ K.d e y = x := by
  let z i := (q i).f m x
  obtain ⟨y, hy⟩ := (s.exact e (x - lift r z)).mpr
    ⟨by rw [map_sub,hx,s.p_lift,sub_self],fun i => by
      rw [map_sub,s.q_lift]; exact sub_self _⟩
  refine ⟨-lift r y,by rw [map_neg,s.p_lift,neg_zero],?_⟩
  rw [map_neg, neg_eq_iff_add_eq_zero]
  have he : K.d e (lift r y) + x = lift r (fun i => z i + B.d e (y i)) := by
    rw [← sub_add_cancel x (lift r z), ← hy,j]
    simp [lift,Finset.sum_add_distrib]; abel
  rw [he]
  exact s.lift_cycle _ (he ▸ (K.cycle_d e _).add c)

lemma qiso : p.Qiso := by
  have sur : ∀ i, Function.Surjective (p.f i) := by
    intro i x
    obtain ⟨y,rfl⟩ := s.surj i x
    exact ⟨_,s.p_ab i y⟩
  apply (p.shortExact_ker sur).qiso_g_iff.mpr
  intro m
  rw [Cx.exact_iff]
  intro x c
  let e : (m-1)+1=m := sub_add_cancel _ _
  obtain ⟨y,h,hy⟩ := s.chase e _ (p.f_val_ker x) (c.map p.ker.ι)
  exact (Cx.bdry_iff e _).mpr ⟨⟨y,h⟩,Subtype.ext hy⟩

lemma isGE (d : ℤ) (ha : A.IsGE d) : K.IsGE d := by
  intro i h
  have := ha i h
  have : Subsingleton (B.E i) := (s.surj i).subsingleton
  have g (x : K.E i) : x = 0 := by
    obtain ⟨a,rfl⟩ := s.horizontal _ x (fun _ => Subsingleton.elim ..)
    rw [Subsingleton.elim a 0,map_zero]
  exact ⟨fun x y => (g x).trans (g y).symm⟩

end SplitExtension
end OAI.NumberTheory.Transcendence.IteratedPeriods.Katz
