module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Sensitive
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Splice
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Shoot
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Carry
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Card.Reader
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Across
import OAI.NumberTheory.Langlands.AF.Faithful.AFFullSub
import OAI.CategoryTheory.Langlands.ProlongationEmbedding
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic
import OAI.NumberTheory.Langlands.EquivBasic

/-!
# Printer and LitPorts from cohomology
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open CategoryTheory.Langlands

open scoped Ac ENNReal
open ED ArithmeticIntersections Arith Scope
variable {C : Ac.{0}} [Tensor C]
  {U : Scope C} {R : Arith} {P : U.Paint R} {F : AF R.C C}
  {s : Scalar R} {T : Target C}

section
variable {D : Ac} [Tensor D] {j : TFun C D}

private theorem strip_from (jf : j.Full) (ja : j.Faithful)
    {G : AF R.C D} (e : AI (F.seq j.toAF) G)
    (move : ∀ A X, IsoA (G A ⊗ₒ j X) (G (A ⊗ₒ wb P X)))
    (nat : ∀ {A B X Y} (f : Mor A B) (g : Mor X Y),
      G.map f ⊗ₐ j.map g ≫ₐ (move B Y).hom =
      (move A X).hom ≫ₐ G.map (f ⊗ₐ (wb P).map g)) :
    Nonempty (StripPF P (R.obj.seq F)) := by
  let i := P.F.seq R.objT
  let E (X : C) (A : R.C) : IsoA (j (F (i X ⊗ₒ A))) (j (X ⊗ₒ F A)) :=
    (e.app _).trans <| (G.iso (tBraid ..)).trans <|
    (move A X).symm.trans <| (tBraid ..).trans <|
    ((tLeft _).iso (e.app A).symm).trans (j.mul ..)
  suffices ∀ {X Y : C} {A B : R.C} (f : Mor X Y) (g : Mor A B),
      j.map (F.map (i.map f ⊗ₐ g)) ≫ₐ (E Y B).hom =
        (E X A).hom ≫ₐ j.map (f ⊗ₐ F.map g) by
    refine ⟨⟨fun X A => jf.preimageIso ja (E X (R.obj A)), ?_⟩⟩
    intro _ _ _ _ f g
    apply ja
    rw [AF.map_seq, AF.map_seq, jf.map_preimageIso_hom, jf.map_preimageIso_hom]
    exact this f (R.obj.map g)
  intro X Y A B f g
  have n (Z Z' : R.C) (k : Mor Z Z') :
      j.map (F.map k) ≫ₐ (e.app _).hom = _ := e.natural k
  have sq : G.map (g ⊗ₐ i.map f) ≫ₐ (move B Y).inv =
      (move A X).inv ≫ₐ G.map g ⊗ₐ j.map f := by
    apply (move A X).hom_isIso.cancel_left.mp
    rw [← raₐ% nat]
    simp
  have b : j.map f ⊗ₐ G.map g ≫ₐ _ ◁ₐ (e.app B).inv =
      _ ◁ₐ (e.app A).inv ≫ₐ j.map f ⊗ₐ j.map (F.map g) := by
    have t : G.map g ≫ₐ (e.app B).inv = _ := e.symm.natural g
    rw [tMap_seq_tMap, tMap_seq_tMap, Mor.seq_aid, Mor.aid_seq, t]
    rfl
  dsimp [E, tLeft]
  simp only [Mor.seq_assoc]
  rw [raₐ% n, ← raₐ% G.map_seq, tBraid_nat, raₐ% G.map_seq, raₐ% sq,
    raₐ% tBraid_nat, raₐ% b, j.mul_nat]

end

open Prolongation FundamentalCurve

variable [Serre.Available.{0}] [Abel C] [Measured C] [TensorMeasured C]
  {t : CohomTape C}

/-- At the unary site horizontal wires are an equivalence. Move
actuality across the equivalence (choose the representative
sequence upstairs by applying an inverse). -/
private theorem actual (V : Site P t) (eq : V.s.wire.IsEquiv) (sc : V.s.wire.Scales 1)
    (w : Light C) (X : Prolongation V.s.H) (h : length V.s.H X ≠ ∞) :
    ∃ A, Nonempty (IsoA (V.up A) X) := by
  let U := Prolongation.repr X
  let E := eq.equiv
  let Y := Q C (SeqA.map E.inverse U)
  let g := mapT V.s.wire sc
  let z : IsoA (SeqA.map V.s.wire.toAF (SeqA.map E.inverse U)) U :=
    SeqA.shape.iso (fun _ => E.counit.app _) (fun e => (E.counit.natural _).symm)
  let i : IsoA (g Y) X := (Q _).iso z
  obtain ⟨A, ⟨a⟩⟩ := w Y (by rw [← length_map _ sc]; erw [Length.iso _ i]; exact h)
  exact ⟨A,⟨((incTIso _ sc).app A).symm.trans ((g.iso a).trans i)⟩⟩

variable [R.Coherent] [Division]
  {R' : Arith} {s' : Scalar R'} {L : TFun R.B R'.B}

theorem Site.lit (V : Site P t) (eq : V.s.wire.IsEquiv) (sc : V.s.wire.Scales 1)
    (w : Light C) (b : Cabinet P s s' T L)
    (len_mass : ∀ X, U.sys.mass X = Langlands.len C X)
    (short : ∀ {X Y Z : C} {f : Mor X Y} {g : Mor Y Z}, ShortExactA f g → T.short f g) :
    ∃ G, Printer P s T G ∧ ∀ {S R₁} {P₁ : Paint S R₁} (x : Port P P₁), Partner V x → LitPort x G := by
  have := V.complete
  have faith : V.up.Faithful := eq.faithful.seq (inc_faithful _)
  have full : V.up.Full :=
    eq.full.seq ((inc_faithful _).full_of_sub_surjective (fun _ => inc_sub_surj))
  obtain ⟨F, ⟨i⟩⟩ : ∃ F : AF R.C C, Nonempty (AI (F.seq V.up.toAF) V.mid) := by
    choose X a using fun A => actual V eq sc w (V.mid A) (V.rr.finite0 _ _)
    exact ⟨_, ⟨full.liftIso faith V.mid X (fun A => (a A).some)⟩⟩
  refine ⟨R.obj.seq F, ?_, ?_⟩
  · have lex : V.mid.LeftExact := V.F.exactC.leftExact.seq (V.good.leftExact _)
    obtain ⟨p⟩ := strip_from full faith i V.move V.move_nat
    refine b.sensitive ((lex.of_iso i.symm).of_seq faith) ?_ len_mass short p
    intro A
    apply (ENNReal.ofReal_eq_ofReal_iff ((Langlands.len C).nonneg _) (R.capacity_nonneg ..)).mp
    rw [← sc.len_eq, ← length_inc, ← V.mid_length]
    exact (length _).iso (i.app A)
  · intro S R₁ P₁ x z m hm
    obtain ⟨p,K,K',a,⟨L⟩⟩ := z m hm
    exact ⟨_, _, _, K.stocked, K'.stocked, K.reader (a.recognize i).some, L.joins⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
