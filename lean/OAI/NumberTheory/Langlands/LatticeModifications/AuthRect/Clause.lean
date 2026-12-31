module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Rect
public import OAI.NumberTheory.Langlands.BiproDefs
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.AbelBipro
import OAI.NumberTheory.Langlands.AbelSbBasic
import Mathlib.Data.Fintype.BigOperators

/-!
# Rectangular cuts are exactly those with a PP presentation by rectangular entries

This addresses the syntax for rectangular approximation in Paper 4,
`pairing:396`, using finite sums of tensor-product arrows for entries of equations.
See `rect_iff_clause` and `projected_clause`.
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.AuthRect

open Pair
open scoped Ac

/-! ## Entries -/

variable {C : Ac} [Tensor C]
  {X Y X' Y' X'' Y'' : C}

/-- Finite sum of tensors of left and right maps. -/
@[expose]
def Entry (a : Mor (X ⊗ₒ Y) (X' ⊗ₒ Y')) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : ι → Mor X X') (g : ι → Mor Y Y'),
    a = ∑ i, f i ⊗ₐ g i

namespace Entry

open CategoryTheory.Langlands

variable {a b : Mor (X ⊗ₒ Y) (X' ⊗ₒ Y')}

theorem pure (f : Mor X X') (g : Mor Y Y') : Entry (f ⊗ₐ g) :=
  ⟨Unit, inferInstance, fun _ => f, fun _ => g, by simp⟩

theorem one (X Y : C) : Entry (aid (X ⊗ₒ Y)) := by
  rw [← tMap_aid]
  exact pure ..

theorem zero : Entry (0 : Mor (X ⊗ₒ Y) (X' ⊗ₒ Y')) := by
  simpa using pure (0 : Mor X X') (0 : Mor Y Y')

theorem add (ha : Entry a) (hb : Entry b) : Entry (a + b) := by
  obtain ⟨ι, _, f, g, rfl⟩ := ha
  obtain ⟨κ, _, f', g', rfl⟩ := hb
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim f f', Sum.elim g g', by simp [Fintype.sum_sum_type]⟩

theorem neg (ha : Entry a) : Entry (-a) := by
  obtain ⟨ι, _, f, g, rfl⟩ := ha
  exact ⟨ι, inferInstance, -f, g, by simp [neg_tMap]⟩

theorem sub (ha : Entry a) (hb : Entry b) : Entry (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem sum {ι : Type*} (s : Finset ι) {a : ι → Mor (X ⊗ₒ Y) (X' ⊗ₒ Y')}
    (h : ∀ i, Entry (a i)) : Entry (∑ i ∈ s, a i) :=
  Finset.sum_induction a Entry (fun _ _ => add) zero (fun i _ => h i)

theorem seq (ha : Entry a) {c : Mor (X' ⊗ₒ Y') (X'' ⊗ₒ Y'')} (hc : Entry c) :
    Entry (a ≫ₐ c) := by
  obtain ⟨ι, _, f, g, rfl⟩ := ha
  obtain ⟨κ, _, f', g', rfl⟩ := hc
  rw [Mor.sum_seq]
  apply sum
  intro i
  rw [Mor.seq_sum]
  apply sum
  intro j
  rw [tMap_seq_tMap]
  exact pure ..

end Entry

/-! ## Single-clause presentations -/

/-- A compressed PP formula: one auxiliary variable, one constraint, one output. This
is in particular a PP formula in the manuscript sense `∃z. c z = 0 ∧ p z = x`. -/
@[expose]
def Clause [Abel C] (U : Sb (X ⊗ₒ Y)) : Prop :=
  ∃ (A B E F : C) (c : Mor (A ⊗ₒ B) (E ⊗ₒ F)) (p : Mor (A ⊗ₒ B) (X ⊗ₒ Y)),
    Entry c ∧ Entry p ∧ U = p.push c.ker

/-! ### Diagonal slots -/

section

variable {ι : Type*} [Finite ι]
  (A B : ι → C)

/-- Direct sum of pairs as a diagonal summand in a tensor product. -/
private def emb :
    Mor (bipro fun i => A i ⊗ₒ B i) (bipro A ⊗ₒ bipro B) :=
  bipro.desc fun i => bipro.incl A i ⊗ₐ bipro.incl B i

/-- Read out only the desired coordinates. -/
private def read :
    Mor (bipro A ⊗ₒ bipro B) (bipro fun i => A i ⊗ₒ B i) :=
  bipro.lift fun i => bipro.proj A i ⊗ₐ bipro.proj B i

private theorem emb_read : emb A B ≫ₐ read A B = aid _ := by
  apply bipro.ext_out
  intro i
  rw [Mor.seq_aid, emb, ← Mor.seq_assoc, bipro.incl_desc]
  apply bipro.ext_in
  intro j
  rw [Mor.seq_assoc, read, bipro.lift_proj, tMap_seq_tMap]
  by_cases h : i = j
  · subst j; simp [tMap_aid]
  · simp [bipro.incl_proj_ne _ h]

variable [Abel C]

private theorem range_emb : Rect (emb A B).range := by
  let := Fintype.ofFinite ι
  have e : (emb A B).range =
      Finset.univ.sup fun i => (bipro.incl A i ⊗ₐ bipro.incl B i).range := by
    refine eq_of_forall_ge_iff fun U => ?_
    rw [← U.ker_proj]
    simp only [Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Mor.range_le_ker_iff, emb]
    refine ⟨fun h i => ?_, fun h => bipro.ext_out (fun i => ?_)⟩
    · simpa using congrArg (bipro.incl _ i ≫ₐ ·) h
    · simpa using h i
  rw [e]
  refine Finset.sup_induction .bot (fun _ h _ => h.sup) (fun i _ => ?_)
  rw [← Mor.push_top]
  exact .push _ _ .top

private theorem ker_read : Rect (read A B).ker := by
  let := Fintype.ofFinite ι
  have e : (read A B).ker =
      Finset.univ.inf fun i => (bipro.proj A i ⊗ₐ bipro.proj B i).ker := by
    refine eq_of_forall_le_iff fun U => ?_
    rw [← U.range_incl]
    simp only [Finset.le_inf_iff, Finset.mem_univ, forall_true_left, Mor.range_le_ker_iff, read]
    refine ⟨fun h i => ?_, fun h => bipro.ext_in (fun i => ?_)⟩
    · simpa using congrArg (· ≫ₐ bipro.proj _ i) h
    · simpa using h i
  rw [e]
  refine Finset.inf_induction .top (fun _ h _ => h.inf) (fun i _ => ?_)
  rw [← Mor.pull_bot]
  exact .pull _ _ .bot

/-- The diagonal selector need not itself be a product, but transports Rect cuts. -/
private theorem selector {U : Sb (bipro A ⊗ₒ bipro B)} (h : Rect U) :
    Rect ((read A B ≫ₐ emb A B).push U) ∧
    Rect ((read A B ≫ₐ emb A B).pull U) := by
  have hf := ker_read A B
  have hg := range_emb A B
  have e := emb_read A B
  generalize read A B = f, emb A B = g at *
  constructor
  · have eq : (f ≫ₐ g).push U = (U ⊔ f.ker) ⊓ g.range := by
      rw [Mor.seq_push, ← Mor.pull_push, ← Mor.push_pull, ← Mor.seq_pull, e, Mor.aid_pull]
    exact eq.symm ▸ (h.sup hf).inf hg
  · have eq : (f ≫ₐ g).pull U = U ⊓ g.range ⊔ f.ker := by
      rw [Mor.seq_pull, ← Mor.push_pull, ← Mor.pull_push, ← Mor.seq_push, e, Mor.aid_push]
    exact eq.symm ▸ (h.inf hg).sup hf

end

variable [Abel C]

/-! ### From equations to Rect -/

section

omit [Abel C] in
private theorem factor {ι : Type} [Fintype ι] (f : ι → Mor X X') (g : ι → Mor Y Y') :
    (∑ i, f i ⊗ₐ g i) =
      let A := fun _ : ι => X'
      let B := fun _ : ι => Y'
      bipro.lift f ⊗ₐ bipro.lift g ≫ₐ
      (read A B ≫ₐ emb A B) ≫ₐ
      bipro.desc (fun _ => aid X') ⊗ₐ bipro.desc (fun _ => aid Y') := by
  dsimp only
  rw [Mor.seq_assoc, ← Mor.seq_assoc (bipro.lift _ ⊗ₐ _), read, emb,
    bipro.seq_lift, bipro.desc_seq, bipro.lift_desc]
  simp [tMap_seq_tMap, tMap_aid]

variable {a : Mor (X ⊗ₒ Y) (X' ⊗ₒ Y')}

theorem Entry.push (ha : Entry a) {U} (h : Rect U) : Rect (a.push U) := by
  obtain ⟨ι, _, f, g, rfl⟩ := ha
  rw [factor, Mor.seq_push, Mor.seq_push]
  exact .push _ _ (selector _ _ (.push _ _ h)).1

theorem Entry.pull (ha : Entry a) {U} (h : Rect U) : Rect (a.pull U) := by
  obtain ⟨ι, _, f, g, rfl⟩ := ha
  rw [factor, Mor.seq_pull, Mor.seq_pull]
  exact .pull _ _ (selector _ _ (.pull _ _ h)).2

theorem Clause.rect {U : Sb (X ⊗ₒ Y)} (h : Clause U) : Rect U := by
  obtain ⟨_, _, _, _, _, _, hc, hp, rfl⟩ := h
  rw [← Mor.pull_bot]
  exact hp.push (hc.pull .bot)

end

/-! ### Arbitrarily many (finitely many) variables and equations -/

theorem matrix_clause {ι κ : Type*} [Finite ι] [Finite κ]
    {A B : ι → C} {E F : κ → C}
    (c : Mor (bipro fun i => A i ⊗ₒ B i) (bipro fun j => E j ⊗ₒ F j))
    (p : Mor (bipro fun i => A i ⊗ₒ B i) (X ⊗ₒ Y))
    (hc : ∀ j i, Entry (bipro.entry c j i))
    (hp : ∀ i, Entry (bipro.incl (fun i => A i ⊗ₒ B i) i ≫ₐ p)) :
    Clause (p.push c.ker) := by
  refine ⟨_, _, _, _, read A B ≫ₐ c ≫ₐ emb E F, read A B ≫ₐ p, ?_, ?_, ?_⟩
  · let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    rw [bipro.via]
    apply Entry.sum
    intro i
    rw [read, bipro.lift_proj]
    refine (Entry.pure ..).seq ?_
    rw [← Mor.seq_assoc, bipro.via]
    apply Entry.sum
    intro j
    rw [emb, bipro.incl_desc, Mor.seq_assoc _ c]
    exact (hc j i).seq (Entry.pure ..)
  · let := Fintype.ofFinite ι
    rw [bipro.via]
    apply Entry.sum
    intro i
    rw [read, bipro.lift_proj]
    exact (Entry.pure ..).seq (hp _)
  · rw [Mor.seq_push, Mor.ker_seq]
    have h : (read A B).Epic :=
      Mor.Epic.of_seq (f := emb A B) (by rw [emb_read, Mor.epic_iff_range, Mor.range_aid])
    have k : (emb E F).Monic :=
      Mor.Monic.of_seq (g := read E F) (by rw [emb_read, Mor.monic_iff_ker, Mor.ker_aid])
    rw [h.push_pull, Mor.ker_seq, k.ker, Mor.pull_bot]

/-- Arbitrary finite system of homogeneous linear equations with tensor variables and
entries sums of tensor maps, with output on a designated variable. -/
theorem projected_clause {ι κ : Type*} [Finite ι] [Finite κ]
    {A B : ι → C} {E F : κ → C}
    (c : Mor (bipro fun i => A i ⊗ₒ B i) (bipro fun j => E j ⊗ₒ F j))
    (hc : ∀ j i, Entry (bipro.entry c j i)) (output : ι) :
    Clause ((bipro.proj (fun i => A i ⊗ₒ B i) output).push c.ker) := by
  apply matrix_clause c _ hc
  intro i
  by_cases h : i = output
  · subst i
    rw [bipro.incl_proj]
    exact .one ..
  · rw [bipro.incl_proj_ne _ h]
    exact .zero

/-! ## From Rect to equations -/

section

private theorem pack (X Y X' Y' : C) :
    ∃ (A B : C)
        (f : Mor (A ⊗ₒ B) (X ⊗ₒ Y)) (g : Mor (A ⊗ₒ B) (X' ⊗ₒ Y'))
        (i : Mor (X ⊗ₒ Y) (A ⊗ₒ B)) (j : Mor (X' ⊗ₒ Y') (A ⊗ₒ B)),
      Entry f ∧ Entry g ∧ Entry i ∧ Entry j ∧
      ∀ x y, f (i x + j y) = x ∧ g (i x + j y) = y := by
  refine ⟨bip X X', bip Y Y', bip.fst ⊗ₐ bip.fst, bip.snd ⊗ₐ bip.snd,
    bip.inl ⊗ₐ bip.inl, bip.inr ⊗ₐ bip.inr, .pure .., .pure .., .pure .., .pure ..,
    fun x y => ?_⟩
  simp [← Mor.seq_apply, tMap_seq_tMap, tMap_aid]

variable {A B E F : C}

private theorem combine {c : Mor (A ⊗ₒ B) (X ⊗ₒ Y)}
    {d : Mor (A ⊗ₒ B) (X' ⊗ₒ Y')}
    (hc : Entry c) (hd : Entry d) :
    ∃ (E F : C) (e : Mor (A ⊗ₒ B) (E ⊗ₒ F)), Entry e ∧
      ∀ z, e z = 0 ↔ c z = 0 ∧ d z = 0 := by
  obtain ⟨_, _, f, g, i, j, _, _, hi, hj, h⟩ := pack X Y X' Y'
  refine ⟨_, _, _, (hc.seq hi).add (hd.seq hj), fun z => ?_⟩
  rw [Mor.add_apply, Mor.seq_apply, Mor.seq_apply]
  constructor
  · intro he
    specialize h (c z) (d z)
    rw [he, Mor.map_zero, Mor.map_zero] at h
    exact ⟨h.1.symm, h.2.symm⟩
  · rintro ⟨hc', hd'⟩
    simp [hc', hd']

/-- Combine two formulas: add a constraint on the outputs, and emit a linear
combination. The new auxiliary variable packs the two old ones. -/
theorem Clause.compose {U : Sb (X ⊗ₒ Y)} {V : Sb (X' ⊗ₒ Y')}
    (hu : Clause U) (hv : Clause V)
    {a : Mor (X ⊗ₒ Y) (E ⊗ₒ F)} {b : Mor (X' ⊗ₒ Y') (E ⊗ₒ F)}
    (ha : Entry a) (hb : Entry b)
    {p : Mor (X ⊗ₒ Y) (A ⊗ₒ B)} {q : Mor (X' ⊗ₒ Y') (A ⊗ₒ B)}
    (hp : Entry p) (hq : Entry q)
    {T : Sb (A ⊗ₒ B)}
    (ht : ∀ z, z ∈ T ↔ ∃ x ∈ U, ∃ y ∈ V, a x = b y ∧ p x + q y = z) :
    Clause T := by
  obtain ⟨R, S, _, _, c, u, hc, hu, rfl⟩ := hu
  obtain ⟨R', S', _, _, d, v, hd, hv, rfl⟩ := hv
  obtain ⟨_, _, f, g, i, j, hf, hg, _, _, split⟩ := pack R S R' S'
  have hx := hf.seq hu
  have hy := hg.seq hv
  obtain ⟨_, _, _, he, e0⟩ := combine (hf.seq hc) (hg.seq hd)
  obtain ⟨_, _, _, he', e0'⟩ := combine he ((hx.seq ha).sub (hy.seq hb))
  refine ⟨_, _, _, _, _, _, he', (hx.seq hp).add (hy.seq hq), Sb.ext (fun z => ?_)⟩
  simp only [ht, Mor.mem_push, Mor.mem_ker, e0', e0, Mor.seq_apply, Mor.add_apply,
    Mor.sub_apply, sub_eq_zero]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, _, ⟨s, hs, rfl⟩, e, h⟩
    refine ⟨i r + j s, ?_⟩
    rw [(split r s).1, (split r s).2]
    exact ⟨⟨⟨hr, hs⟩, e⟩, h⟩
  · rintro ⟨w, ⟨⟨hr, hs⟩, e⟩, h⟩
    exact ⟨_, ⟨_, hr, rfl⟩, _, ⟨_, hs, rfl⟩, e, h⟩

end

namespace Clause

theorem top : Clause (⊤ : Sb (X ⊗ₒ Y)) :=
  ⟨X, Y, X, Y, _, _, .zero, .one .., by simp⟩

theorem bot : Clause (⊥ : Sb (X ⊗ₒ Y)) :=
  ⟨X, Y, X, Y, _, _, .one .., .one .., by simp⟩

variable {U V : Sb (X ⊗ₒ Y)}

theorem inf (hu : Clause U) (hv : Clause V) : Clause (U ⊓ V) :=
  hu.compose hv (.one ..) (.one ..) (.one ..) .zero (by simp)

theorem sup (hu : Clause U) (hv : Clause V) : Clause (U ⊔ V) :=
  hu.compose hv (E := X) (F := Y) .zero .zero (.one ..) (.one ..) (by simp [Sb.mem_sup])

theorem pull (hu : Clause U) {f : Mor (X' ⊗ₒ Y') (X ⊗ₒ Y)} (hf : Entry f) :
    Clause (f.pull U) :=
  hu.compose top (.one ..) hf .zero (.one ..) (by simp)

theorem push (hu : Clause U) {f : Mor (X ⊗ₒ Y) (X' ⊗ₒ Y')} (hf : Entry f) :
    Clause (f.push U) := by
  obtain ⟨_, _, _, _, _, _, hc, hp, rfl⟩ := hu
  exact ⟨_, _, _, _, _, _, hc, hp.seq hf, (Mor.seq_push ..).symm⟩

end Clause

/-- Rectangularity in the `Pair.Rect` syntax iff by equations. Both use positions
(the `X`,`Y` parameters), not just the ambient tensor object. -/
theorem rect_iff_clause {U : Sb (X ⊗ₒ Y)} : Rect U ↔ Clause U := by
  refine ⟨fun h => ?_, Clause.rect⟩
  induction h with
  | top => exact .top
  | bot => exact .bot
  | inf _ _ i j => exact i.inf j
  | sup _ _ i j => exact i.sup j
  | pull _ _ _ i => exact i.pull (.pure ..)
  | push _ _ _ i => exact i.push (.pure ..)

end OAI.NumberTheory.Langlands.LatticeModifications.AuthRect
