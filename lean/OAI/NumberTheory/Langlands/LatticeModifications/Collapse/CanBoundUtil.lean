module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.CanBound
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.SupportUtil

/-!
# Building certificates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open Lab MvPolynomial

variable {ι : Type} [Finite ι] {free more : Set (ι → ℝ)}
variable {j k : ℕ} {A B : MvPolynomial ι ℂ} {c d : ℝ}

namespace Cost

theorem nonneg (h : Cost free j A c) : 0 ≤ c := by
  induction h with
  | zero => exact le_rfl
  | one => exact zero_le_one
  | step _ _ ih => exact ih
  | add _ _ ih ih' => exact add_nonneg ih ih'
  | smul _ z ih => exact mul_nonneg (norm_nonneg z) ih
  | mono _ h ih => exact ih.trans h

theorem subset (h : Cost free j A c) (le : free ⊆ more) : Cost more j A c := by
  induction h with
  | zero => exact zero
  | one => exact one
  | step _ hu ih => exact ih.step (le hu)
  | add _ _ ih ih' => exact ih.add ih'
  | smul _ z ih => exact ih.smul z
  | mono _ h ih => exact ih.mono h

theorem dir {u} (hu : u ∈ free) : Cost free 1 (Euler.dir (rc u)) 1 :=
  mul_one (Euler.dir (rc u)) ▸ one.step hu

theorem C (z : ℂ) : Cost free 0 (C z) ‖z‖ := by
  simpa only [mul_one, smul_eq_C_mul] using one (free := free) |>.smul z

theorem neg (h : Cost free j A c) : Cost free j (-A) c := by simpa using h.smul (-1)

theorem sub (h : Cost free j A c) (i : Cost free j B d) : Cost free j (A - B) (c + d) :=
  sub_eq_add_neg A B ▸ h.add i.neg

theorem mul (h : Cost free j A c) (i : Cost free k B d) :
    Cost free (j + k) (A * B) (c * d) := by
  induction h with
  | zero => rw [zero_mul, zero_mul]; exact zero
  | one => simpa using i
  | step _ hu ih =>
    rw [add_right_comm, mul_assoc]
    exact ih.step hu
  | add _ _ ih ih' =>
    rw [add_mul, add_mul]
    exact ih.add ih'
  | smul _ z ih =>
    rw [smul_mul_assoc, mul_assoc]
    exact ih.smul z
  | mono _ h ih => exact ih.mono <| mul_le_mul_of_nonneg_right h i.nonneg

theorem pow (h : Cost free j A c) (n : ℕ) : Cost free (j * n) (A ^ n) (c ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_zero]; exact one
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.mul_succ]
    exact ih.mul h

variable {κ : Type*} {s : Finset κ} {F : κ → MvPolynomial ι ℂ} {w : κ → ℝ}

theorem sum (h : ∀ i ∈ s, Cost free j (F i) (w i)) :
    Cost free j (∑ i ∈ s, F i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem prod {deg : κ → ℕ} (h : ∀ i ∈ s, Cost free (deg i) (F i) (w i)) :
    Cost free (∑ i ∈ s, deg i) (∏ i ∈ s, F i) (∏ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, Finset.prod_empty]; exact one
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

end Cost

variable {E X : Type} [AddCommMonoid E] {S : E → X → Prop} {v : E → ι → ℝ}
  {χ Q : X → MvPolynomial ι ℂ} {pay pay' : Set E} {r r' : List E} {n m : ℕ}

namespace CanBound

theorem weaken (h : CanBound S v χ Q j c pay r free n)
    (cost : c ≤ d) (free' : free ⊆ more) (pay'le : pay ⊆ pay') (depth : n ≤ m) :
    CanBound S v χ Q j d pay' r more m := by
  induction h generalizing more m with
  | leaf h eq => exact leaf ((h.mono cost).subset free') eq
  | cover dom _ _ ih ih' => exact cover dom (ih free' depth) (ih' free' depth)
  | spend h _ _ ih ih' =>
    cases m with
    | zero => cases depth
    | succ m =>
      have d := Nat.le_of_succ_le_succ depth
      exact spend (pay'le h) (ih free' d) (ih' (Set.insert_subset_insert free') d)

theorem mono_depth (h : CanBound S v χ Q j c pay r free n) (dep : n ≤ m) :
    CanBound S v χ Q j c pay r free m := h.weaken le_rfl (by rfl) (by rfl) dep

theorem mono_cost (h : CanBound S v χ Q j c pay r free n) (cost : c ≤ d) :
    CanBound S v χ Q j d pay r free n := h.weaken cost (by rfl) (by rfl) le_rfl

theorem congr {χ' Q' : X → MvPolynomial ι ℂ}
    (h : CanBound S v χ Q j c pay r free n)
    (eqχ : ∀ x, Joint S r x → χ x = χ' x)
    (eqQ : ∀ x, Joint S r x → Q x = Q' x) :
    CanBound S v χ' Q' j c pay r free n := by
  induction h with
  | leaf cost eq =>
    refine leaf cost fun x hx => ?_
    rw [← eqQ x hx, ← eqχ x hx, eq x hx]
  | cover dom _ _ ih ih' =>
    exact cover dom (ih (fun x hx => eqχ x hx.2) (fun x hx => eqQ x hx.2))
      (ih' (fun x hx => eqχ x hx.2) (fun x hx => eqQ x hx.2))
  | spend h _ _ ih ih' =>
    exact spend h (ih (fun x hx => eqχ x hx.2) (fun x hx => eqQ x hx.2)) (ih' eqχ eqQ)

private theorem dom_cons (h : ∀ g ∈ r, ∃ d ∈ r', Dom d g)
    (u : E) : ∀ g ∈ u :: r, ∃ d ∈ u :: r', Dom d g := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl|hg
  · exact ⟨_, List.mem_cons_self, .refl _⟩
  obtain ⟨d, hd, le⟩ := h g hg
  exact ⟨d, List.mem_cons_of_mem _ hd, le⟩

theorem restrict (h : CanBound S v χ Q j c pay r free n)
    (dom : ∀ g ∈ r, ∃ d ∈ r', Dom d g)
    (inc : Joint S r' ≤ Joint S r) :
    CanBound S v χ Q j c pay r' free n := by
  induction h generalizing r' with
  | leaf cost eq => exact leaf cost fun x hx => eq x (inc x hx)
  | cover d _ _ ih ih' =>
    obtain ⟨g, hg, le⟩ := d
    obtain ⟨d, hd, le'⟩ := dom g hg
    exact cover ⟨d, hd, le'.trans le⟩
      (ih (dom_cons dom _) fun x hx => ⟨hx.1, inc x hx.2⟩)
      (ih' (dom_cons dom _) fun x hx => ⟨hx.1, inc x hx.2⟩)
  | spend h _ _ ih ih' =>
    exact spend h (ih (dom_cons dom _) fun x hx => ⟨hx.1, inc x hx.2⟩) (ih' dom inc)

theorem subset (h : CanBound S v χ Q j c pay r free n) (inc : r ⊆ r') :
    CanBound S v χ Q j c pay r' free n :=
  h.restrict (fun g hg => ⟨g, inc hg, .refl g⟩) fun _ hx => hx.subset inc

theorem of_dom (mon : ∀ ⦃d e⦄, Dom d e → S d ≤ S e)
    (h : CanBound S v χ Q j c pay r free n)
    (dom : ∀ g ∈ r, ∃ d ∈ r', Dom d g) :
    CanBound S v χ Q j c pay r' free n := by
  refine h.restrict dom fun x hx => Joint.iff_forall.2 fun g hg => ?_
  obtain ⟨d, hd, le⟩ := dom g hg
  exact mon le _ (hx.get hd)

theorem zero (hc : 0 ≤ c) (eq : ∀ x, Joint S r x → Q x = 0) :
    CanBound S v χ Q j c pay r free n :=
  leaf (.mono .zero hc) fun x hx => by rw [eq x hx]; simp

theorem reduce (mon : ∀ ⦃d e⦄, Dom d e → S d ≤ S e)
    {u : E} (dom : ∃ g ∈ r, Dom g u)
    (h : CanBound S v χ Q j c pay (u :: r) free n) :
    CanBound S v χ Q j c pay r free n :=
  h.of_dom mon fun d hd => by
    rcases List.mem_cons.mp hd with rfl | hd
    · exact dom
    · exact ⟨d, hd, .refl _⟩

/-- Cover by a nonempty list. -/
theorem cover_many (mon : ∀ ⦃d e⦄, Dom d e → S d ≤ S e)
    (l : List E) (hl : l ≠ [])
    (dom : ∃ g ∈ r, Dom g l.sum)
    (cov : ∀ d ∈ l, CanBound S v χ Q j c pay (d :: r) free n) :
    CanBound S v χ Q j c pay r free n := by
  induction l generalizing r with
  | nil => contradiction
  | cons d l ih =>
    have hd := cov d List.mem_cons_self
    rw [List.sum_cons] at dom
    by_cases h : l = []
    · rw [h, List.sum_nil, add_zero] at dom
      exact reduce mon dom hd
    · refine cover dom hd (ih h ⟨_, List.mem_cons_self, .refl _⟩ fun d' hd' => ?_)
      refine (cov d' (List.mem_cons_of_mem _ hd')).subset ?_
      intro x hx; simp only [List.mem_cons] at *
      exact hx.imp_right Or.inr

theorem diff (h : CanBound S v χ Q j c pay r free n)
    (hA : Cost free k A d) :
    CanBound S v χ (fun x => Euler.diff A (Q x)) (k + j) (d * c) pay r free n := by
  induction h with
  | leaf cost eq =>
    exact leaf (hA.mul cost) fun x hx => by rw [Euler.diff_mul, eq x hx]
  | cover dom _ _ ih ih' => exact cover dom (ih hA) (ih' hA)
  | spend h _ _ ih ih' =>
    exact spend h (ih hA) (ih' (hA.subset (Set.subset_insert ..)))

end CanBound

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse
