module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Lens
public import OAI.NumberTheory.Langlands.StepSum
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Saturation in a lens
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Filter

namespace Lens

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
  {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
  {X Y : B.N} {X' Y' : ∀ i, (B' i).N} (L : Lens e U e')

/-- The clause allowing new crossings: an ISO written as a linear combination
of composites (old passive, one available crossing, new passives). -/
def Closed : Prop :=
  ∀ {J : Type} [Fintype J]
    {X : J → B.N} {X' : J → ∀ i, (B' i).N} (x : ∀ j, L.Cross (X j) (X' j))
    {Y : B.N} {Y' : ∀ i, (B' i).N}
    (f : ∀ j, Mor Y (X j)) (g : ∀ j i, Mor (X' j i) (Y' i))
    (c : Heart.Clasp L.E (e.eval Y) (fun i => (e' i).eval (Y' i))),
    (∑ j, L.E.map (e.eval.map (f j)) ≫ₐ (L.clasp (x j)).iso.hom ≫ₐ
      (L.clasp (x j)).map c (fun i => (e' i).eval.map (g j i))) = c.iso.hom →
    ∃ y : L.Cross Y Y', L.clasp y = c

lemma pas_iff_clasp (x : L.Cross X X') (y : L.Cross Y Y') (f : Mor X Y)
    (g : ∀ i, Mor (X' i) (Y' i)) :
    L.Pas x y f g ↔ (L.clasp x).Rel (L.clasp y) (e.eval.map f)
      (fun i => (e' i).eval.map (g i)) := .rfl

variable {L}

lemma Closed.one (h : L.Closed) (x : L.Cross X X') (f : Mor Y X)
    (g : ∀ i, Mor (X' i) (Y' i))
    (c : Heart.Clasp L.E (e.eval Y) (fun i => (e' i).eval (Y' i)))
    (hc : L.E.map (e.eval.map f) ≫ₐ (L.clasp x).iso.hom ≫ₐ
      (L.clasp x).map c (fun i => (e' i).eval.map (g i)) = c.iso.hom) :
    ∃ y : L.Cross Y Y', L.clasp y = c :=
  h (fun _ : Unit => x) (fun _ => f) (fun _ => g) c (by simpa using hc)

lemma Closed.along (h : L.Closed) (x : L.Cross X X') (f : IsoA X Y)
    (g : ∀ i, Mor (X' i) (Y' i)) (hg : ∀ᶠ i in U.f, (g i).IsIso) :
    ∃ y : L.Cross Y Y', L.Pas x y f.hom g := by
  let P := Heart.plan U H'
  let gg i := (e' i).eval.map (g i)
  have hg' : ∀ᶠ i in U.f, (gg i).IsIso := hg.mono fun i => (e' i).eval.map_isIso
  have ok : P.ok (fun i => (e' i).eval (Y' i)) := by
    obtain ⟨b, hb⟩ := (L.clasp x).ok
    exact ⟨b, (hb.and hg').mono fun i ⟨hi, ji⟩ => ((len _).iso ji.iso).ge.trans hi⟩
  let F := L.E.iso (e.eval.iso f)
  let G := (P.map_isIso (L.clasp x).obj (P.obj _ ok) hg').iso
  let c : Heart.Clasp L.E _ _ :=
    ⟨ok, F.symm.trans ((L.clasp x).iso.trans G)⟩
  obtain ⟨y, hy⟩ := h.one x f.inv g c rfl
  refine ⟨y, ?_⟩
  rw [pas_iff_clasp, hy, Heart.Clasp.rel_iff]
  exact F.hom_inv_seq _

section Sum

variable {J : Type} [Finite J]
  {W : J → B.N} {W' : ∀ i, J → (B' i).N}
  (P : BiproData W) (P' : ∀ i, BiproData (W' i))
  (w : ∀ j, L.Cross (W j) (fun i => W' i j))

lemma Closed.sumData (h : L.Closed) :
    ∃ y : L.Cross P.obj (fun i => (P' i).obj),
      (∀ j, L.Pas (w j) y (P.incl j) (fun i => (P' i).incl j)) ∧
      ∀ j, L.Pas y (w j) (P.proj j) (fun i => (P' i).proj j) := by
  let := Fintype.ofFinite J
  let Q := e.eval.mapBipro P
  let Q' i := (e' i).eval.mapBipro (P' i)
  let x j := L.clasp (w j)
  let c : Heart.Clasp L.E (e.eval P.obj) (fun i => (e' i).eval (P' i).obj) :=
    Heart.Clasp.sum Q Q' x
  obtain ⟨y, hy⟩ := h w P.proj (fun j i => (P' i).incl j) c (by
    have hi j : L.E.map (e.eval.map (P.incl j)) ≫ₐ c.iso.hom =
        (L.clasp (w j)).iso.hom ≫ₐ
        (L.clasp (w j)).map c (fun i => (e' i).eval.map ((P' i).incl j)) :=
      (Heart.Clasp.rel_iff (x j) c ..).mp (Heart.Clasp.rel_incl Q Q' x j)
    simp_rw [← hi, ← Mor.seq_assoc, ← Mor.sum_seq]
    exact (congrArg (· ≫ₐ c.iso.hom) (L.E.mapBipro Q).total).trans (Mor.aid_seq _))
  refine ⟨y, ?_, ?_⟩
  · intro j
    rw [pas_iff_clasp, hy]
    exact Heart.Clasp.rel_incl Q Q' x j
  · intro j
    rw [pas_iff_clasp, hy]
    exact Heart.Clasp.rel_proj Q Q' x j

lemma Closed.sum (h : L.Closed) :
    ∃ y : L.Cross (bipro W) (fun i => bipro (W' i)),
      (∀ j, L.Pas (w j) y (bipro.incl W j) (fun _ => bipro.incl _ j)) ∧
      ∀ j, L.Pas y (w j) (bipro.proj W j) (fun _ => bipro.proj _ j) :=
  h.sumData (biproData W) (fun i => biproData (W' i)) w

end Sum
end Lens
end OAI.NumberTheory.Langlands.LatticeModifications
