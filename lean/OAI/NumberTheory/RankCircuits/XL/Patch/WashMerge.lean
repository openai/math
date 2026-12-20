module
public import OAI.NumberTheory.RankCircuits.XL.Patch.Wash

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.XL.Wash
noncomputable section

variable {p : Nat.Primes}
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]

/-! Pullback and merge of independent tone blocks. -/

section Pull
variable {α β : Type}
variable {B : Type} [CommRing B] [Algebra ℤ_[p] B]
variable (φ : A →ₐ[ℤ_[p]] B) (f : α → A)

theorem map_stain (l : Line α) :
    φ (stain p f l) = stain p (φ ∘ f) l := by
  induction l with
  | nil => simp
  | cons i _ ih =>
    rw [stain_cons, stain_cons, map_mul, ih]
    cases i <;> simp

theorem map_deep (w : Weight α) (n : ℕ) :
    (w.deep p f n).map φ.toLinearMap = w.deep p (φ ∘ f) n := by
  apply le_antisymm
  · refine Submodule.map_le_iff_le_comap.mpr (Weight.deep_le fun l hl => ?_)
    change φ (stain p f l) ∈ w.deep p _ n
    rw [map_stain]
    exact w.stain_mem_deep p _ hl
  · refine Weight.deep_le fun l hl => ?_
    exact ⟨_, w.stain_mem_deep p _ hl, map_stain φ f l⟩

variable {f}
theorem Ties.pull (hi : Function.Injective φ) {t : Tone α β}
    (h : Ties p t (φ ∘ f)) : Ties p t f := by
  intro l m hl hm
  obtain ⟨_, u, hu⟩ := h hl hm
  refine ⟨hl, u, ?_⟩
  rw [← map_deep, ← map_stain, ← map_stain, ← map_smul, ← map_sub] at hu
  obtain ⟨x, hx, hx'⟩ := hu
  rwa [← hi hx']

end Pull

variable {ι : Type} {α β : ι → Type} (t : ∀ i, Tone (α i) (β i))

open Classical in
def merge : Tone (Sigma α) (Sigma β) where
  val x := (t x.1).val x.2
  pos x := (t x.1).pos x.2
  color
    | ⟨i, a⟩, ⟨j, b⟩ => if h : j = i then (t i).color a (h ▸ b) else 0

namespace merge

variable (f : Sigma α → A) {i : ι}

def send (l : Line (α i)) : Line (Sigma α) := l.map (Option.map (Sigma.mk i))

theorem mass_send (l : Line (α i)) : (merge t).mass (send l) = (t i).mass l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (merge t).mass (_ :: send l) = _
    rw [Weight.mass_cons, ih]; cases x <;> rfl

omit [Algebra ℤ_[p] A] in
theorem stain_send (l : Line (α i)) :
    stain p f (send l) = stain p (f ∘ Sigma.mk i) l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change stain p f (_ :: send l) = _
    rw [stain_cons, ih]; cases x <;> rfl

open Classical in
theorem tail_send (l : Line (α i)) (j : ι) (b : β j) :
    (merge t).tail (send l) ⟨j, b⟩ = if h : j = i then (t i).tail l (h ▸ b) else 0 := by
  induction l with
  | nil => simp [send]
  | cons x l ih =>
    change (merge t).tail (_ :: send l) _ = _
    rw [Tone.tail_cons, Pi.add_apply, ih]
    by_cases h : j = i
    · subst j; cases x <;> simp [merge]
    · cases x <;> simp [merge, h]

theorem dye_send {l m : Line (α i)} (h : Dye p (t i).toWeight (f ∘ Sigma.mk i) l m) :
    Dye p (merge t).toWeight f (send l) (send m) := by
  obtain ⟨hm, u, hu⟩ := h
  refine ⟨by rw [mass_send, mass_send, hm], u, ?_⟩
  rw [mass_send, stain_send, stain_send]
  refine Weight.deep_le ?_ hu
  intro k hk
  rw [← stain_send]
  exact Weight.stain_mem_deep _ _ _ (by rw [mass_send]; exact hk)

def supported (s : Finset ι) (l : Line (Sigma α)) : Prop :=
  ∀ ⦃x : Sigma α⦄, some x ∈ l → x.1 ∈ s

theorem tail_zero {s : Finset ι} {l : Line (Sigma α)}
    (hl : supported s l) (hi : i ∉ s) (b : β i) :
    (merge t).tail l ⟨i, b⟩ = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [Tone.tail_cons, Pi.add_apply, ih (fun _ h => hl (by simp [h])), add_zero]
    rcases x with _ | ⟨j, x⟩
    · rfl
    · have hj : j ∈ s := hl (List.mem_cons_self ..)
      have hij : i ≠ j := by rintro rfl; contradiction
      simp [merge, hij]

theorem singleton {l : Line (Sigma α)} (hl : supported {i} l) :
    ∃ k : Line (α i), l = send k := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons x l ih =>
    obtain ⟨k, rfl⟩ := ih (fun _ h => hl (List.mem_cons_of_mem _ h))
    rcases x with _ | ⟨j, x⟩
    · exact ⟨none :: k, rfl⟩
    · have : j = i := Finset.mem_singleton.mp (hl (List.mem_cons_self ..))
      subst j
      exact ⟨some x :: k, rfl⟩

theorem split [DecidableEq ι] {s : Finset ι} {l : Line (Sigma α)}
    (hl : supported (insert i s) l) :
    ∃ (k : Line (α i)) (r : Line (Sigma α)), none ∉ k ∧ supported s r ∧ l.Perm (send k ++ r) := by
  induction l with
  | nil => exact ⟨[], [], by simp, (fun _ h => by cases h), .refl _⟩
  | cons x l ih =>
    obtain ⟨k, r, hk, hr, hp⟩ := ih (fun _ h => hl (List.mem_cons_of_mem _ h))
    by_cases h : ∃ a, x = some (Sigma.mk i a)
    · obtain ⟨a, rfl⟩ := h
      exact ⟨some a :: k, r, by simp [hk], hr, hp.cons _⟩
    · refine ⟨k, x :: r, hk, ?_, (hp.cons _).trans List.perm_middle.symm⟩
      rintro ⟨j, y⟩ hy
      rcases List.mem_cons.mp hy with rfl | hy
      · have hj : j ∈ insert i s := hl (List.mem_cons_self ..)
        apply (Finset.mem_insert.mp hj).resolve_left
        rintro rfl
        exact h ⟨_, rfl⟩
      · exact hr hy

theorem ties [Finite ι] (o : ι) (hc : ∀ i, i ≠ o → (t i).Clear)
    (ht : ∀ i, Ties p (t i) (f ∘ Sigma.mk i)) :
    Ties p (merge t) f := by
  classical
  let := Fintype.ofFinite ι
  intro l m hm ht'l
  suffices ∀ s : Finset ι, supported (insert o s) l → supported (insert o s) m →
      Dye p (merge t).toWeight f l m from this Finset.univ (fun _ _ => by simp) (fun _ _ => by simp)
  intro s
  induction s using Finset.induction_on generalizing l m with
  | empty =>
    intro hl hm'
    obtain ⟨k, rfl⟩ := singleton hl
    obtain ⟨j, rfl⟩ := singleton hm'
    rw [mass_send, mass_send] at hm
    refine dye_send t f (ht o hm (funext fun b => ?_))
    simpa [tail_send] using congrFun ht'l ⟨o, b⟩
  | insert i s his ih =>
    rw [Finset.insert_comm]
    by_cases hio : i = o
    · rw [hio, Finset.insert_idem]; exact ih hm ht'l
    intro hl hm'
    have hi : i ∉ insert o s := by simp [hio, his]
    obtain ⟨k, r, hk, hr, pl⟩ := split hl
    obtain ⟨j, r', hj, hr', pm⟩ := split hm'
    rw [Weight.mass_perm _ pl, Weight.mass_perm _ pm, Weight.mass_append,
      Weight.mass_append, mass_send, mass_send] at hm
    rw [Tone.tail_perm _ pl, Tone.tail_perm _ pm, Tone.tail_append, Tone.tail_append] at ht'l
    have kt : (t i).tail k = (t i).tail j := by
      funext b
      simpa [tail_zero t hr hi, tail_zero t hr' hi, tail_send] using congrFun ht'l ⟨i, b⟩
    have km := hc i hio hk hj kt
    rw [km, add_right_inj] at hm
    have kt' : (merge t).tail (send k) = (merge t).tail (send j) := by
      funext ⟨a, b⟩
      rw [tail_send, tail_send, kt]
    rw [kt', add_right_inj] at ht'l
    exact (Dye.perm pl).trans (((dye_send t f (ht i km kt)).append
      (ih hm ht'l hr hr')).trans (Dye.perm pm.symm))

end merge
end
end OAI.NumberTheory.RankCircuits.XL.Wash
