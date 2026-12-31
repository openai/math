module

public import OAI.NumberTheory.Langlands.ED.Target.TargetBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Taking sums of pencils
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ED bip
open scoped Ac

variable {C : Ac} {T : Target C} {X Y Z X' Y' Z' : C}

section
variable [Abel C]

lemma sum_short {f : Mor X Y} {g : Mor Y Z} {f' : Mor X' Y'} {g' : Mor Y' Z'}
    (h : ShortExactA f g) (h' : ShortExactA f' g') :
    ShortExactA (map f f') (map g g') where
  monic := by
    intro x y hx
    simp at hx
    exact el_ext (h.monic hx.1) (h'.monic hx.2)
  exact := by
    intro y
    constructor
    · intro hy
      simp at hy
      obtain ⟨x,r⟩ := (h.exact _).mp hy.1
      obtain ⟨x',r'⟩ := (h'.exact _).mp hy.2
      exact ⟨pair x x',by simp [r,r']⟩
    · rintro ⟨x,rfl⟩
      simp
      exact ⟨(h.exact _).mpr ⟨_,rfl⟩, (h'.exact _).mpr ⟨_,rfl⟩⟩
  epic := by
    intro z
    obtain ⟨y,r⟩ := h.epic (fst.act z)
    obtain ⟨y',r'⟩ := h'.epic (snd.act z)
    exact ⟨pair y y',by simp [r,r']⟩

end

lemma short_sum (e : T.Effective) {f : Mor X Y} {g : Mor Y Z}
    {f' : Mor X' Y'} {g' : Mor Y' Z'}
    (h : T.short f g) (h' : T.short f' g') :
    T.short (map f f') (map g g') := by
  obtain ⟨r⟩ := e.realization
  rw [r.short_iff] at h h' ⊢
  let j := r.j
  apply (sum_short h h').of_iso (j.bipIso _ _).symm (j.bipIso _ _).symm (j.bipIso _ _).symm
  all_goals apply ext_out <;> simp [j,← AF.map_seq]

private def turnArrow (X Y U V : C) :
    Mor (bip (bip X Y) (bip U V)) (bip (bip X U) (bip Y V)) :=
  lift (map fst fst) (map snd snd)

private def turn (X Y U V : C) :
    IsoA (bip (bip X Y) (bip U V)) (bip (bip X U) (bip Y V)) :=
  ⟨turnArrow .., turnArrow ..,
    by apply ext_in <;> apply ext_in <;> simp [turnArrow],
    by apply ext_in <;> apply ext_in <;> simp [turnArrow]⟩

lemma duo (e : T.Effective) {a b : Mor X Y} {p q : Mor Y Z}
    {a' b' : Mor X' Y'} {p' q' : Mor Y' Z'}
    (h : T.short (lift a b) (desc p q)) (h' : T.short (lift a' b') (desc p' q')) :
    T.short (lift (map a a') (map b b')) (desc (map p p') (map q q')) := by
  apply e.iso (short_sum e h h') (.refl _) (turn ..) (.refl _)
  · apply ext_in <;> apply ext_in <;> simp [turn,turnArrow]
  · apply ext_out <;> apply ext_out <;> simp [turn,turnArrow,lift_desc,Mor.seq_add]

variable [Division] {d : Type} [Fintype d]

abbrev duetD (A B : Diagram d C) : Diagram d C where
  obj W := bip (A W) (B W)
  map a := map (A.map a) (B.map a)

lemma duo_pencil (e : T.Effective) {A B : Diagram d C} {D}
    (h : IsPencil T D A) (k : IsPencil T D B) : IsPencil T D (duetD A B) where
  domain := h.domain
  id W i := by simp [duetD,h.id W i,k.id W i]
  comp _ _ _ i j l f g := by
    simp [duetD,h.comp i j l,k.comp i j l,bip.map_seq_map]
  add _ _ i j f g := by
    apply ext_in <;> simp [duetD,h.add i j,k.add i j,Mor.add_seq,Mor.seq_add]
  scalar W i a := by
    apply ext_in <;> simp [duetD,h.scalar W i,k.scalar W i,e.natural]
  pencil W i a := by
    have neg {X Y X' Y' : C} (p : Mor X Y) (q : Mor X' Y') : -map p q = map (-p) (-q) := by
      apply ext_in <;> simp
    dsimp only [duetD]
    rw [neg]
    exact duo e (h.pencil W i a) (k.pencil W i a)

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
