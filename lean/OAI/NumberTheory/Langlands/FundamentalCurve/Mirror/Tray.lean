module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tape.Sampler
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.PackTree

/-! Sample tuples and selection of subrows. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Spindle
open scoped Ac

set_option autoImplicit false

namespace Tray

variable {I J : Type} [Fintype I] [Fintype J]
variable {C : Ac.{0}} [Abel C] {X Y : C}

abbrev cols (I : Type) [Fintype I] (X : C) := (Col.num I).eval X

abbrev row (X : C) (i : I) : Mor (cols I X) X := (Col.copies I X).proj i

abbrev stack : (I → Mor Y X) → Mor Y (cols I X) := (Col.copies I X).lift

lemma ext {x y : El (cols I X)} (h : ∀ i, row X i x = row X i y) : x = y :=
  Tape.pack_ext _ h

@[simp] lemma row_stack (f : I → Mor Y X) (i x) : row X i (stack f x) = f i x := by
  rw [row,stack,←Mor.seq_apply,Pack.lift_proj]

def arr (x : I → El X) : El (cols I X) := ∑ i, (Col.copies I X).inc i (x i)

@[simp] lemma row_arr (x : I → El X) (i) : row X i (arr x) = x i := by
  simp only [row,arr,Mor.map_sum,←Mor.seq_apply]
  rw [Finset.sum_eq_single i, Pack.diag, Mor.aid_apply]
  · intro j _ h; rw [Pack.off _ h,Mor.zero_apply]
  · simp

def sel (X : C) (m : J → I) : Mor (cols I X) (cols J X) := stack fun j => row X (m j)


@[simp] lemma row_sel (m : J → I) (j x) : row X j (sel X m x) = row X (m j) x :=
  row_stack ..

abbrev parallel (I : Type) [Fintype I] (f : Mor X Y) : Mor (cols I X) (cols I Y) :=
  (Col.num I).map f

@[simp] lemma row_par (f : Mor X Y) (x) (i : I) :
    row Y i (parallel I f x) = f (row X i x) :=
  (Mor.seq_apply ..).symm.trans ((Mor.congr (Pack.map_proj _ _ f (Col.positions I i)) x).trans
    (Mor.seq_apply ..))

lemma par_monic {f : Mor X Y} (h : f.Monic) : (parallel I f).Monic := by
  intro x y e
  exact ext fun i => h (by rw [←row_par,←row_par,e])

lemma par_sel (f : Mor X Y) (m : J → I) :
    parallel I f ≫ₐ sel Y m = sel X m ≫ₐ parallel J f :=
  Mor.ext fun _ => ext (by simp)

lemma mem_par {f : Mor X Y} {x : El (cols I Y)} :
    x ∈ (parallel I f).range ↔ ∀ i, row Y i x ∈ f.range := by
  constructor
  · rintro ⟨y,rfl⟩ i
    exact ⟨_,(row_par _ _ _).symm⟩
  · intro h
    choose y hy using show ∀ i, ∃ z, f z = row Y i x from h
    exact ⟨arr y, ext (by simp [hy])⟩

variable {σ : Type}

abbrev sample (T : Tape σ X) (e : I → σ) :=
  T.sample (Col.copies _ _) e

lemma mem {T : Tape σ X} {e : I → σ} {x} :
    x ∈ sample T e ↔ ∃ f ∈ T, ∀ i, f (e i) = row X i x := T.mem_sample ..


lemma thin (T : Tape σ X) (e : I → σ) (m : J → I) :
    (sel X m).push (sample T e) = sample T (e ∘ m) := by
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨f,hf,h⟩ := mem.mp hy
    exact mem.mpr ⟨f,hf,by simp [h]⟩
  · intro x hx
    obtain ⟨f,hf,h⟩ := mem.mp hx
    exact ⟨arr (f ∘ e),mem.mpr ⟨f,hf,by simp⟩,
      ext (fun j => (row_sel ..).trans ((row_arr ..).trans (h j)))⟩

variable [Measured C]

lemma growth (T : Tape σ X) {e : I → σ} {f : J → σ}
    (h : Set.range e ⊆ Set.range f) : rk (sample T e) ≤ rk (sample T f) := by
  choose m hm using fun i => h ⟨i,rfl⟩
  rw [show e = f ∘ m from (funext hm).symm, ←thin]
  exact (len C).sb_push_le ..

lemma rk_le (T : Tape σ X) (e : I → σ) : rk (sample T e) ≤ T.mass :=
  (len C).rk_le_src _

lemma length :
    len C (cols I X) = Fintype.card I * len C X := by
  let e := (Col.copies I X).iso (Pack.biproPack X I) (.refl X)
  rw [(len C).iso e,(len C).apply_bipro]
  simp

end Tray

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
