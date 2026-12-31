module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tape.Families

/-! Encoding from generators/reproduction. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

namespace Tape

open scoped Ac

variable {C : Ac} [Abel C] {ι : Type*} {X Y A : C} {T : Tape ι X}

lemma sum_values {J : Type*} {s : Finset J} {f : J → ι → El X}
    (h : ∀ j ∈ s, f j ∈ T) :
    (fun i => ∑ j ∈ s, f j i) ∈ T := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact T.zero_mem
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact T.add_mem (h a (by simp)) (ih fun j hj => h j (by simp [hj]))

lemma has_sum {J : Type*} {s : Finset J} {f : J → ι → Mor A X}
    (h : ∀ j ∈ s, T.has (f j)) :
    T.has (fun i => ∑ j ∈ s, f j i) := fun a => by
  simp only [Mor.sum_apply]
  exact sum_values (f := fun j i => f j i a) (fun j hj => h j hj a)

lemma has_desc {J : Type*} [Fintype J] {Z : J → C} {f : ∀ j, ι → Mor (Z j) X}
    (h : ∀ j, T.has (f j)) :
    T.has (fun i => bipro.desc (f · i)) := by
  intro a
  rw [← bipro.sum_incl_proj a]
  simp only [Mor.map_sum, bipro.desc_incl_apply]
  exact sum_values (f := fun j i => f j i _) (fun j _ => h j _)

variable {β : Type*} {w : β → ι → Mor Y X}

/-- Tape spanned by generators; also every family is spanned. -/
structure Weave (T : Tape ι X) (w : β → ι → Mor Y X) : Prop where
  ok j : T.has (w j)
  all : ∃ (J : Type) (_ : Fintype J) (b : J → β) (a : J → Mor T.src Y),
    ∀ i, T.val i = ∑ j, a j ≫ₐ w (b j) i

lemma Weave.expand (h : T.Weave w) {u} (hu : u ∈ T) :
    ∃ (J : Type) (_ : Fintype J) (b : J → β) (y : J → El Y),
      ∀ i, u i = ∑ j, w (b j) i (y j) := by
  obtain ⟨x, rfl⟩ := hu
  obtain ⟨J, _, b, a, ha⟩ := h.all
  exact ⟨J, ‹_›, b, fun j => a j x, by simp [read, ha]⟩

lemma Weave.routes (h : T.Weave w) {κ : Type*} {U : Tape κ A} {e : κ → ι} {g : κ → Mor X A}
    (hg : ∀ j, U.has (fun k => w j (e k) ≫ₐ g k)) :
    T.routes U e g := by
  intro u hu
  obtain ⟨J, _, b, y, hy⟩ := h.expand hu
  simp_rw [hy, Mor.map_sum, ← Mor.seq_apply]
  exact sum_values (f := fun j k => (w (b j) (e k) ≫ₐ g k) (y j))
    (fun j _ => hg _ (y j))

/-- Reproduction through finitely many chosen generators and coordinates. -/
lemma weave {J : Type} [Fintype J] (b : J → β) (e : J → ι) (d : J → Mor X Y)
    (h : ∀ k i, w k i = ∑ j, w k (e j) ≫ₐ d j ≫ₐ w (b j) i) :
    ∃ T : Tape ι X, T.Weave w := by
  classical
  let Z := fun _ : J => X
  let f (i : ι) : Mor (bipro Z) X := ∑ j, bipro.proj Z j ≫ₐ d j ≫ₐ w (b j) i
  let S : Sb (bipro Z) := (bipro.lift (f ∘ e) - aid _).ker
  have hS (x : El (bipro Z)) : x ∈ S ↔ ∀ j, f (e j) x = bipro.proj Z j x := by
    simp only [S, Mor.mem_ker, Mor.sub_apply, bipro.lift_apply, Mor.aid_apply, sub_eq_zero]
    constructor
    · intro H j
      simpa using congrArg (bipro.proj Z j).act H
    · exact fun H => bipro.el_ext (by simpa using H)
  let T : Tape ι X :=
    { src := S.obj, val := fun i => S.incl ≫ₐ f i
      detect := by
        refine ⟨Finset.univ.image e, fun x y h => S.incl_monic (bipro.el_ext ?_)⟩
        intro j
        rw [← (hS _).mp (S.incl_mem x), ← (hS _).mp (S.incl_mem y)]
        simpa using h (e j) (Finset.mem_image_of_mem e (Finset.mem_univ j)) }

  refine ⟨T, ?_, J, ‹_›, b, fun j => S.incl ≫ₐ bipro.proj Z j ≫ₐ d j, ?_⟩
  · intro k y
    let z : El (bipro Z) := bipro.tuple (fun j => w k (e j) y)
    have hz (i) : f i z = w k i y := by
      simpa [f, z] using (Mor.congr (h k i) y).symm
    have : z ∈ S := (hS _).mpr (by intro j; rw [hz]; simp [z])
    obtain ⟨x, hx⟩ := Sb.mem_iff.mp this
    refine ⟨x, funext fun i => ?_⟩
    change (S.incl ≫ₐ f i) x = _
    rw [Mor.seq_apply, hx, hz]
  · intro i
    simp only [T, f, Mor.seq_sum, Mor.seq_assoc]

/-- If some generators already span the rest and are independent, then we know mass. -/
lemma Weave.mass [Measured C] (h : T.Weave w)
    {J : Type*} [Fintype J] (b : J → β)
    (span : ∀ k, ∃ c : J → Mor Y Y, ∀ i, w k i = ∑ j, c j ≫ₐ w (b j) i)
    (indep : ∀ y : J → El Y, (∀ i, (∑ j, w (b j) i (y j)) = 0) → ∀ j, y j = 0) :
    T.mass = Fintype.card J * len C Y := by
  let f (i : ι) := bipro.desc (fun j => w (b j) i)
  have hf : T.has f := has_desc (f := fun j => w (b j)) (fun _ => h.ok _)
  have hf_inj (x y) (h : ∀ i, f i x = f i y) : x = y := by
    rw [← sub_eq_zero]; apply bipro.el_ext
    simpa using indep (fun j => bipro.proj (fun _ : J => Y) j (x-y)) (fun i => by
      have : f i (x-y) = 0 := by simp [h]
      rw [← bipro.sum_incl_proj (x-y)] at this
      simpa only [f, Mor.map_sum, bipro.desc_incl_apply] using this)
  have hf_surj (x) : ∃ y, ∀ i, f i y = T.val i x := by
    have lift (k y) : ∃ a, ∀ i, f i a = w k i y := by
      obtain ⟨c, hc⟩ := span k
      refine ⟨∑ j, bipro.incl (fun _ : J => Y) j (c j y), fun i => ?_⟩
      simpa [f, Mor.map_sum] using (Mor.congr (hc i) y).symm
    choose a ha using lift
    obtain ⟨J', _, b', c, hc⟩ := h.all
    exact ⟨∑ j, a (b' j) (c j x), by simp [Mor.map_sum, ha, hc]⟩
  simpa [Length.apply_bipro] using (hf.le_mass hf_surj).antisymm (hf.mass hf_inj)

end Tape

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
