module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.DarkCabinet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ED.Family
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic

/-!
# Printer: criteria via left exactness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open CategoryTheory.Langlands

open scoped Ac ENNReal
open ED ArithmeticIntersections Arith Scope
variable {C : Ac.{0}} [Tensor C] [Abel C] [Measured C]
  {U : Scope C} {R : Arith} {P : U.Paint R}
  {s : Scalar R} {T : Target C}

abbrev StripPF (P : U.Paint R) (G : AF R.B C) :=
  BiAI (((tensorBi R.B).pre P.F.toAF (.id _)).post G)
       ((tensorBi C).pre (.id _) G)

variable [Division] {R' : Arith} {s' : Scalar R'} {L : TFun R.B R'.B}
  (c : Cabinet P s s' T L)

include c

omit [Abel C] [Measured C] in
theorem StripPF.linear {G : AF R.B C} (p : StripPF P G) (a) (A) :
    G.map (s.target.scalar a A) = T.scalar a (G A) := by
  let X := tUnit C
  let e : IsoA (G (P.F X ⊗ₒ A)) (X ⊗ₒ G A) := p.app X A
  have n := p.natural (T.scalar a X) (aid A)
  change G.map (P.F.map _ ▷ₐ _) ≫ₐ e.hom = e.hom ≫ₐ T.scalar _ _ ⊗ₐ G.map (aid A) at n
  have l₁ : P.F.map (T.scalar a X) ▷ₐ A = s.target.scalar a _ := by
    rw [c.seat.linear]
    exact (s.preservesTensor.right _).linear a _
  have l₂ : T.scalar a X ▷ₐ G A = T.scalar a _ := (c.tensor.right _).linear a X
  rw [l₁, G.map_aid, l₂, ← c.effective.natural] at n
  let u : IsoA (P.F X ⊗ₒ A) A := ((tRight A).iso P.F.unit.symm).trans (tLUnit _)
  have t := e.hom_isIso.cancel_right.mp n
  apply (G.iso u).hom_isIso.cancel_left.mp
  change G.map u.hom ≫ₐ _ = G.map u.hom ≫ₐ _
  rw [← G.map_seq, ← c.valid.effective.natural, G.map_seq, t, c.effective.natural]

variable [R.Coherent] {F : AF R.C C} (lex : F.LeftExact)
  (dim : ∀ A, len C (F A) = R.capacity 0 A)

include lex dim

omit c [Tensor C] [Division] in
theorem sensitive {X Y Z : R.C} {f : Mor X Y} {g : Mor Y Z}
    (h : ShortExactA f g)
    (x : R.capacity 0 X = R.deg X) (z : R.capacity 0 Z = R.deg Z) :
    ShortExactA (F.map f) (F.map g) := by
  obtain ⟨e,m⟩ := AF.leftExact_iff.mp lex h
  refine { exact := e, monic := m
           epic := (len_faithful C).epic_of_rk
                   (le_antisymm ((len C).rk_le_tgt _) ?_) }
  apply le_of_add_le_add_left (a := (len C).rk (F.map f))
  rw [(len C).rk_add e, (len C).rk_monic m, dim, dim, dim, x, z, ← R.deg_exact h]
  simpa [chi] using R.chi_le_capacity 0 Y

theorem Cabinet.sensitive (len_mass : ∀ X, U.sys.mass X = len C X)
    (short : ∀ {X Y Z : C} {f : Mor X Y} {g : Mor Y Z}, ShortExactA f g → T.short f g)
    (p : StripPF P (R.obj.seq F)) : Printer P s T (R.obj.seq F) where
  projection := ⟨p⟩
  mass _ := (len_mass _).trans (dim _)
  pencil {d _ D A} silver h := by
    let G := R.obj.seq F
    change IsPencil T D (A.post G)
    refine {
      domain := h.domain
      id w hw := by simpa using! congrArg G.map (h.id w hw)
      comp _ _ _ hw hv hu f g := by simpa using! congrArg G.map (h.comp hw hv hu f g)
      add _ _ hw hv f g := by simpa using! congrArg G.map (h.add hw hv f g)
      scalar w hw a := (congrArg G.map (h.scalar w hw a)).trans (p.linear c a _)
      pencil w hw i := ?_
    }
    have hd := h.domain.axis (h.domain.axis hw i) i
    have s := short (Jet.sensitive lex dim (h.pencil w hw i) (silver _ hw) (silver _ hd))
    change T.short (G.map _) (G.map _) at s
    simp only [Diagram.post, ← G.map_neg]
    apply c.effective.iso s (.refl _) (G.bipIso _ _) (.refl _)
    · simp [G.bipIso_lift]
    · rw [← G.bipIso_desc]
      simp

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
