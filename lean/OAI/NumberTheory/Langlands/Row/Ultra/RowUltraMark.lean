module

public import OAI.NumberTheory.Langlands.Row.Ultra.RowUltra
public import OAI.NumberTheory.Langlands.Row.RowIso

/-! Isomorphism representation for rows on ultraproducts. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Row.Ultra
open Filter Topology
open scoped Ac

variable {I : Type*} {U : UFrame I} {C : I → Ac} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
local notation "D" => U.prodCat C
variable {a b : ∀ i, Row (C i)}

section
variable {E : Ac} {X Y X' Y' X'' Y'' : E}
variable {f : Mor X Y} {g : Mor X' Y'} {h : Mor X'' Y''}

/-- Equality of arrows over equal objects. -/
def Matches (f : Mor X Y) (g : Mor X' Y') : Prop :=
  X = X' ∧ Y = Y' ∧ HEq f g

lemma Matches.refl (f : Mor X Y) : Matches f f := ⟨rfl, rfl, .refl _⟩

lemma Matches.symm (e : Matches f g) : Matches g f := ⟨e.1.symm, e.2.1.symm, e.2.2.symm⟩

lemma Matches.trans (e : Matches f g) (e' : Matches g h) : Matches f h :=
  ⟨e.1.trans e'.1, e.2.1.trans e'.2.1, e.2.2.trans e'.2.2⟩

lemma Matches.eq {g : Mor X Y} (e : Matches f g) : f = g :=
  eq_of_heq e.2.2

lemma matches_exists (f : Mor X Y) (hx : X = X') (hy : Y = Y') :
    ∃ g : Mor X' Y', Matches f g := by
  subst X' Y'
  exact ⟨_, .refl _⟩

lemma Matches.isIso (e : Matches f g) (hf : f.IsIso) : g.IsIso := by
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact hf

lemma Matches.seq {Z Z' : E} {f' : Mor Y Z} {g' : Mor Y' Z'}
    (e : Matches f g) (e' : Matches f' g') : Matches (f ≫ₐ f') (g ≫ₐ g') := by
  obtain ⟨rfl, rfl, rfl⟩ := e
  obtain ⟨_, rfl, rfl⟩ := e'
  exact .refl _

lemma Matches.inv {i : IsoA X Y} (e : Matches i.hom g) {g' : Mor Y' X'}
    (k : g ≫ₐ g' = aid X') : Matches i.inv g' := by
  obtain ⟨rfl, rfl, he⟩ := e
  exact ⟨rfl, rfl, heq_of_eq (by rw [← Mor.seq_aid i.inv, ← k, ← eq_of_heq he,
    ← Mor.seq_assoc, i.inv_hom, Mor.aid_seq])⟩

variable {Z W Z' W' : E} {f' : Mor Z W} {g' : Mor Z' W'}

lemma Matches.tensor [Tensor E] (e : Matches f g) (e' : Matches f' g') :
    Matches (f ⊗ₐ f') (g ⊗ₐ g') := by
  obtain ⟨rfl, rfl, rfl⟩ := e
  obtain ⟨rfl, rfl, rfl⟩ := e'
  exact .refl _

lemma Matches.sum (e : Matches f g) (e' : Matches f' g') :
    Matches (bip.map f f') (bip.map g g') := by
  obtain ⟨rfl, rfl, rfl⟩ := e
  obtain ⟨rfl, rfl, rfl⟩ := e'
  exact .refl _

end

variable {A B : Row (U.prodCat C)}

def Mark (e : A.Iso B) (i : I) {x y : Row (C i)} (f : x.Iso y) : Prop :=
  Matches f.hom (e.hom.atU i)

lemma Mark.unique {e : A.Iso B} {i} {x y : Row (C i)} {f g : x.Iso y}
    (hf : Mark e i f) (hg : Mark e i g) : f = g :=
  Iso.ext (Matches.eq (Matches.trans hf (Matches.symm hg)))

lemma ae_mark (ha : Rep a A) (hb : Rep b B) (e : A.Iso B) :
    ∀ᶠ i in U.f, ∃! f : (a i).Iso (b i), Mark e i f := by
  filter_upwards [ha.2, hb.2, ha.same hb e.same, (U.atU_isIso _).mp e.hom_isIso]
    with i h k hi he
  obtain ⟨g, hg⟩ := matches_exists (e.hom.atU i) h.symm k.symm
  let f : (a i).Iso (b i) := ⟨(hg.isIso he).iso, hi⟩
  have hf : Mark e i f := hg.symm
  exact ⟨f, hf, fun _ h => Mark.unique h hf⟩

lemma iso_ext {e e' : A.Iso B}
    (h : ∀ᶠ i in U.f, ∃ f : (a i).Iso (b i), Mark e i f ∧ Mark e' i f) : e = e' := by
  apply Iso.ext
  exact (U.eq_iff_atU _ _).mpr (h.mono fun _ ⟨_, hf, hf'⟩ =>
    ((Matches.symm hf).trans hf').eq)

lemma iso_of (ha : Rep a A) (hb : Rep b B) (hd : A.dim = B.dim)
    (p : ∀ i, (a i).Iso (b i) → Prop) (hp : ∀ᶠ i in U.f, ∃ f, p i f) :
    ∃ e : A.Iso B, ∀ᶠ i in U.f, ∃ f, p i f ∧ Mark e i f := by
  have h := ha.same_iso hb hd (hp.mono fun _ ⟨f, _⟩ => ⟨f⟩)
  obtain ⟨g, hg⟩ : ∃ g : ∀ i, Mor (A.obj.atU i) (B.obj.atU i),
      ∀ᶠ i in U.f, ∃ f, p i f ∧ Matches f.hom (g i) := by
    refine (U.eventually_exists (P := fun i (g : Mor (A.obj.atU i) (B.obj.atU i)) =>
      ∃ f, p i f ∧ Matches f.hom g)).mp ?_
    filter_upwards [hp, ha.2, hb.2] with i hi e k
    obtain ⟨f, hf⟩ := hi
    obtain ⟨g, hg⟩ := matches_exists f.hom e k
    exact ⟨g, f, hf, hg⟩
  have he := (U.arrow_isIso _ _ g).mpr (hg.mono fun _ ⟨f, _, hf⟩ => hf.isIso f.hom_isIso)
  let e : A.Iso B := ⟨he.iso, h⟩
  refine ⟨e, ?_⟩
  filter_upwards [hg, U.atU_arrow _ _ g] with i hi k
  obtain ⟨f, hp, hf⟩ := hi
  rw [← k] at hf
  exact ⟨f, hp, hf⟩

lemma mark_of_arrow (e : A.Iso B) (f : ∀ i, (a i).Iso (b i))
    (g : ∀ i, Mor (A.obj.atU i) (B.obj.atU i)) (he : U.arrow _ _ g = e.hom)
    (hf : ∀ᶠ i in U.f, Matches (f i).hom (g i)) :
    ∀ᶠ i in U.f, Mark e i (f i) := by
  filter_upwards [hf, U.atU_of_arrow he] with i hi h
  rwa [Mark, h]

end OAI.NumberTheory.Langlands.Row.Ultra
