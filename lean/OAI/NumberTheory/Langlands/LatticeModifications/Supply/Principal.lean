module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Positive

/-!
# Splitting off a principal part

Width nonnegative in each color: split into a plain word of the same
width (retaining all marks) and a signed word of exact width zero.
Purely combinatorial, valid on **all** words, no budgets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

variable {A B : Tokens}

namespace Token

variable {t : Token} {k : ℕ} {c : Col}

theorem width_of_step (h : t.kind = .step k) (c) :
    t.width c = if c = (t.slot,k) then mesh t.addr.n else 0 := by
  rcases c with ⟨i,j⟩; by_cases e : i = t.slot <;> simp [width,h,e]

theorem width_of_mark {d} (h : t.kind = .mark k d) : t.width = 0 := by
  ext; simp [width,h]

theorem width_of_dust {F} (h : t.kind = .dust F) (c) :
    t.width c = if c.1 = t.slot ∧ c ∈ F then -1 else 0 := by
  by_cases e : c.1 = t.slot <;> simp [width,h,e]

theorem width_nonneg (h : ∀ F, t.kind ≠ .dust F) : 0 ≤ t.width := by
  cases e : t.kind with
  | dust => exact (h _ e).elim
  | step => intro c; rw [Pi.zero_apply,width_of_step e]; split; exact (mesh_pos _).le; exact le_rfl
  | mark => rw [width_of_mark e]

end Token

namespace Tokens

theorem Steps.plain (h : A.Steps) : A.Plain := by
  intro t ht
  obtain ⟨_,e⟩ := h t ht
  simp [e]

theorem Plain.mono (h : A.Plain) (s : B ⊆ A) : B.Plain :=
  fun _ t => h _ (s t)

theorem Plain.union (a : A.Plain) (b : B.Plain) : Plain (A ∪ B) :=
  Finset.forall_mem_union.mpr ⟨a,b⟩

theorem Plain.nonneg (a : A.Plain) : 0 ≤ A.width := fun c =>
  Finset.sum_nonneg fun t ht => Token.width_nonneg (a t ht) c

variable {y : Col → ℚ}

open Finset in
/-- Greedy extraction from a plain word; works at every width aligned
on all of its token meshes. -/
theorem Plain.extract (a : A.Plain) (p : 0 ≤ y) (b : y ≤ A.width)
    (g : ∀ t ∈ A, ∀ c, Aligned t.addr.n (y c)) :
    ∃ X ⊆ A, Steps X ∧ width X = y := by
  induction A using Finset.strongInductionOn generalizing y with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|h
    · rw [width_empty] at b
      exact ⟨∅,Subset.refl _, by simp [Steps], width_empty.trans (le_antisymm p b)⟩
    obtain ⟨t, ht, hmin⟩ := A.exists_min_image (fun t => t.addr.n) h
    let R : Tokens := A.erase t
    have sr : R ⊆ A := erase_subset _ _
    have ar : R.Plain := a.mono sr
    by_cases b' : y ≤ R.width
    · obtain ⟨X,s,ok⟩ := ih R (erase_ssubset ht) ar p b' (fun _ u => g _ (sr u))
      exact ⟨X,s.trans sr,ok⟩
    have ds : Disjoint ({t} : Tokens) R := disjoint_singleton_left.mpr (notMem_erase _ _)
    have e : {t} ∪ R = A := by simp [R,ht]
    rw [← e,width_union ds,width_singleton] at b
    rw [Pi.le_def] at b'
    push Not at b'
    obtain ⟨c,cBad⟩ := b'
    have pos : 0 < t.width c := by
      have h := b c; rw [Pi.add_apply] at h
      linarith
    obtain ⟨k,ek⟩ : ∃ k, t.kind = .step k := by
      cases s : t.kind with
      | step => exact ⟨_,rfl⟩
      | mark => simp [Token.width_of_mark s] at pos
      | dust => exact (a t ht _ s).elim
    rw [Token.width_of_step ek] at pos
    split at pos
    case isFalse => contradiction
    case isTrue hc =>
      have enough := (g t ht c).mesh_le ((ar.nonneg c).trans_lt cBad)
      obtain ⟨X,s,v,w⟩ := ih R (erase_ssubset ht) (y:=y-t.width) ar
        (sub_nonneg.mpr (by
          intro d
          rw [Token.width_of_step ek]
          split
          · rename_i hd; simpa [hc,hd] using enough
          · exact p d))
        (sub_le_iff_le_add'.mpr b)
        (fun u z d => (g u (sr z) d).sub (Aligned.token (hmin u (sr z)) _))
      refine ⟨{t} ∪ X, union_subset (singleton_subset_iff.mpr ht) (s.trans sr),
        forall_mem_union.mpr ⟨by simpa using (show ∃ k, t.kind = .step k from ⟨_,ek⟩),v⟩, ?_⟩
      rw [width_union (ds.mono_right s),width_singleton,w,add_sub_cancel]

open Finset in
theorem has_principal (h : 0 ≤ A.width) : ∃ X, Principal A X := by
  classical
  let B : Tokens := A.filter (fun t => ∀ F, t.kind ≠ .dust F)
  let D : Tokens := A \ B
  have s : B ⊆ A := filter_subset _ _
  have bp : B.Plain := fun _ t => (mem_filter.mp t).2
  have dust : ∀ t ∈ D, ∃ F, t.kind = .dust F := by
    intro t ht; by_contra! n
    exact (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,n⟩)
  have dw : D.width ≤ 0 := fun c =>
    sum_nonpos fun t ht => by
      obtain ⟨_,e⟩ := dust t ht
      rw [Token.width_of_dust e]; split <;> simp
  have de : D.width = A.width-B.width := width_sdiff s
  obtain ⟨X,xB,xp,xw⟩ := bp.extract (neg_nonneg.mpr dw)
    (by rw [de,neg_sub]; exact sub_le_self _ h)
    (fun _ _ c => Aligned.neg (Aligned.sum fun t ht => by
      obtain ⟨_,e⟩ := dust t ht
      rw [Token.width_of_dust e]
      split; exact (Aligned.one _).neg; exact .zero _))
  refine ⟨B \ X,sdiff_subset.trans s,bp.mono sdiff_subset,?_,?_⟩
  · rw [width_sdiff xB,xw,de,neg_sub,sub_sub_cancel]
  · intro t tA k d e
    apply mem_sdiff.mpr
    refine ⟨mem_filter.mpr ⟨tA,by simp [e]⟩,?_⟩
    intro tX
    obtain ⟨_,tstep⟩ := xp _ tX
    simp [tstep] at e

end Tokens

theorem Kit.hasPrincipal (K : Kit) : K.HasPrincipal :=
  fun _ _ h => Tokens.has_principal h

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
