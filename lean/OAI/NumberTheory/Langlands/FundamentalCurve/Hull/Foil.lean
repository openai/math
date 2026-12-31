module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Matrix
public import OAI.NumberTheory.Langlands.AbelSb
public import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.ED.K0

/-!
# Assemblers of cuts and the foil property

Think Y an ambient object, X local objects in another category
(one per sector on the pre side, one per label on the post side).
An assembler makes, for each column, a global cut out of local cuts.
We ask preservation of finite lattice operations and scalar matrices (`Foil`).

Here we also define a standard assembler using a family of functors
plus an ambient decomposition.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull

open Spindle ED
open scoped Ac

variable {ι : Type} {G D : Ac.{0}}

variable [Abel G] [Abel D]

/-- Function type of assemblers. -/
abbrev Assembly (X : ι → G) (Y : D) :=
  (c : Col) → (∀ l, Sb (c.eval (X l))) → Sb (c.eval Y)

variable {X : ι → G} {Y : D}

/-- Assembly preserving finite lattice operations and scalar matrices. -/
structure Foil (s : ∀ l, K0 →+* Mor (X l) (X l)) (t : K0 →+* Mor Y Y)
    (f : Assembly X Y) : Prop where
  top (c) : f c ⊤ = ⊤
  bot (c) : f c ⊥ = ⊥
  inf (c u v) : f c (u ⊓ v) = f c u ⊓ f c v
  sup (c u v) : f c (u ⊔ v) = f c u ⊔ f c v
  matrix (c d : Col) (M : Matrix d.pos c.pos K0) (u) :
    f d (fun l ↦ (c.lin d (s l) M).push (u l)) = (c.lin d t M).push (f c u)

lemma Foil.mono {s t} {f : Assembly X Y} (hf : Foil s t f) (c) :
    Monotone (f c) := fun _ _ h ↦ inf_eq_left.mp (by rw [← hf.inf, inf_eq_left.mpr h])

/-- Column extension of a map on the base object. -/
def encol (F : AF G D) {Z : G} (e : Mor (F Z) Y) (c : Col) :
    Mor (F (c.eval Z)) (c.eval Y) :=
  ((c.pack _).af F).map (c.pack _) e

variable [Fintype ι]

/-- Standard assembler: push forward the cuts from local columns, take sum. -/
def semble (F : ι → AF G D) (e : ∀ l, Mor (F l (X l)) Y) : Assembly X Y :=
  fun c u ↦ Finset.univ.sup fun l ↦
    (encol (F l) (e l) c).push ((F l).sub (u l))

omit [Abel G] [Abel D] in
private theorem desc_pack {A : ι → D} {B : ι → D} {Z : D}
    {J : Type} [Fintype J] (p : ∀ l, Pack (A l) (B l) J)
    (q : Pack Y Z J) {e : ∀ l, Mor (A l) Y} (h : (bipro.desc e).IsIso) :
    (bipro.desc fun l ↦ (p l).map q (e l)).IsIso := by
  let := Fintype.ofFinite ι
  obtain ⟨f, he, hf⟩ := h
  let g := fun l ↦ f ≫ₐ bipro.proj _ l
  have hg (l m) : e l ≫ₐ g m = bipro.incl A l ≫ₐ bipro.proj A m := by
    rw [← bipro.incl_desc e l]
    dsimp [g]
    rw [Mor.seq_assoc, ← Mor.seq_assoc _ f, he, Mor.aid_seq]
  have sg : ∑ l, g l ≫ₐ e l = aid Y := by
    dsimp [g]
    simp only [Mor.seq_assoc, ← Mor.seq_sum]
    simpa [bipro.desc] using hf
  refine ⟨bipro.lift (fun l ↦ q.map (p l) (g l)), ?_, ?_⟩
  · apply bipro.ext_out
    intro l
    rw [← Mor.seq_assoc, bipro.incl_desc, Mor.seq_aid]
    apply bipro.ext_in
    intro m
    rw [Mor.seq_assoc, bipro.lift_proj, Pack.map_seq, hg]
    by_cases hl : l = m
    · subst m
      simp
    · rw [bipro.incl_proj_ne _ hl, bipro.incl_proj_ne _ hl]
      exact (p l).ext_out fun _ ↦ by simp
  · rw [bipro.desc, Mor.seq_sum]
    simp only [← Mor.seq_assoc, bipro.lift_proj, Pack.map_seq]
    apply q.ext_in
    intro j
    simp only [Mor.sum_seq, Pack.map_proj]
    rw [← Mor.seq_sum, sg, Mor.seq_aid, Mor.aid_seq]

variable (F : ι → AF G D) (e : ∀ l, Mor (F l (X l)) Y)

omit [Abel G] [Abel D] in
lemma encol_iso (h : (bipro.desc e).IsIso) (c : Col) :
    (bipro.desc fun l ↦ encol (F l) (e l) c).IsIso :=
  desc_pack (fun l ↦ (c.pack _).af (F l)) (c.pack _) h

lemma semble_le {c} {u} {w} :
    semble F e c u ≤ w ↔
    ∀ l, (F l).sub (u l) ≤ (encol (F l) (e l) c).pull w := by
  simp [semble, Finset.sup_le_iff, Mor.push_le_iff]

lemma semble_eq_desc (c u) :
    semble F e c u =
    (bipro.desc fun l ↦ encol (F l) (e l) c).push
      (Sb.prodPi fun l ↦ (F l).sub (u l)) := by
  apply eq_of_forall_ge_iff
  intro w
  rw [semble_le, Mor.push_le_iff, Sb.prodPi_le_iff]
  simp only [← Mor.seq_pull, bipro.incl_desc]

omit [Abel G] [Abel D] in
lemma encol_lin (A : AF G D) {Z} (e : Mor (A Z) Y)
    (s : K0 →+* Mor Z Z) (t : K0 →+* Mor Y Y)
    (h : ∀ a, A.map (s a) ≫ₐ e = e ≫ₐ t a)
    (c d : Col) (M : Matrix d.pos c.pos K0) :
    A.map (c.lin d s M) ≫ₐ encol A e d =
      encol A e c ≫ₐ c.lin d t M := by
  unfold encol Col.lin
  apply ((c.pack _).af A).ext_matrix (d.pack _)
  intro i j
  rw [Mor.seq_assoc, Pack.map_proj,
    ← Mor.seq_assoc (A.map _), ← Mor.seq_assoc]
  rw [Mor.seq_assoc _ ((c.pack _).lin ..),
    ← Mor.seq_assoc _ (((c.pack Z).af A).map ..),
    Pack.inc_map, Mor.seq_assoc e, Pack.inc_lin_proj]
  rw [← h]
  congr 1
  rw [← Pack.inc_lin_proj (c.pack Z) (d.pack Z), A.map_seq, A.map_seq]
  rfl

lemma semble_foil (s : ∀ l, K0 →+* Mor (X l) (X l)) (t : K0 →+* Mor Y Y)
    (he : (bipro.desc e).IsIso)
    (hF : ∀ l, (F l).Exact)
    (hs : ∀ l a, (F l).map (s l a) ≫ₐ e l = e l ≫ₐ t a) :
    Foil s t (semble F e) where
  top c := by
    rw [semble_eq_desc]
    simp only [Pi.top_apply, AF.sub_top, Sb.prodPi_top, Mor.push_top]
    exact (encol_iso F e he c).epic.range
  bot c := by
    rw [semble_eq_desc]
    simp only [Pi.bot_apply, AF.sub_bot, Sb.prodPi_bot, Mor.push_bot]
  inf c u v := by
    simp only [semble_eq_desc, Pi.inf_apply, (hF _).sub_inf, Sb.prodPi_inf]
    exact (encol_iso F e he c).monic.push_inf _ _
  sup c u v := by
    simp only [semble_eq_desc, Pi.sup_apply, (hF _).sub_sup, Sb.prodPi_sup, Mor.push_sup]
  matrix c d M u := by
    apply eq_of_forall_ge_iff
    intro w
    rw [semble_le, Mor.push_le_iff, semble_le]
    refine forall_congr' fun l ↦ ?_
    rw [(hF l).sub_push, Mor.push_le_iff, ← Mor.seq_pull,
      encol_lin _ _ _ _ (hs l), Mor.seq_pull]

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull
