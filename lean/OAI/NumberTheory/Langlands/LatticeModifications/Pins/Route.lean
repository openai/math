module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Play
public import OAI.NumberTheory.Langlands.WireSys.Over
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Routes for slot operators

1. Tagging is equivariant for pack reindexing along strict wire changes.
2. A tag tested in any active extension returns the test rank in the raw cell.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pins

open scoped Ac
open WireSys Probability.Langlands.Amal

variable {A C : Ac.{0}} [Tensor A] [Tensor C] {Γ : Store.{0}}
    {R : ChartBook Γ} {K : PackOn R C} {P T : WireSys C} {Λ : Type}
    {G : P.Amplifier K T} {J : TFun A C}

lemma Tag.same {z z' : Tuple Λ C} {d}
    (h : Tag G J d z) (s : z.Same z') :
    Tag G J d z' := by
  obtain ⟨t,b,h,r⟩ := h
  exact ⟨t,b,same_trans (same_symm s) h,r⟩

lemma exists_tag (G : P.Amplifier K T) (J : TFun A C) (z : Tuple Λ C)
    (t) (i : IsoA z.obj (K.bat t)) :
    ∃ d, Tag G J d z := by
  let b l := i.inv ≫ₐ z.op l ≫ₐ i.hom
  refine ⟨fun l => G.close t (code P J (b l)), t,b, ⟨i,fun l => ?_⟩,fun _ => rfl⟩
  exact (IsoA.hom_inv_seq ..).symm

section Map
variable {F : TFun C C} {J' : TFun A C}


def tuck (f : T.EmbOver F T) (e : J.seq F = J') :
    (T.pull J).Emb (T.pull J') :=
  e ▸ ((T.pullEmb J).seq f).toEmb

/-- Track heterogeneous equality via equality of total-space cuts. -/
def wrap (T : WireSys C) {X} (p : T.pred X) : (X : C) × T.pred X := ⟨X,p⟩

lemma wrap_inj (T : WireSys C) {X} : Function.Injective (wrap T (X := X)) := by
  intro x y h
  exact eq_of_heq (Sigma.mk.inj h).2

lemma wrap_tuck (f : T.EmbOver F T) (e : J.seq F = J') {X}
    (p : (T.pull J).pred X) :
    wrap T (X := J' X) (tuck f e p) = wrap T (f (X := J X) p) := by
  subst e; rfl

lemma wrap_lift {X Y} {p : T.pred X} {q : T.pred Y} (e : wrap T p = wrap T q)
    (f : ∀ {X}, T.pred X → ((Y : C) × T.pred Y)) :
    f p = f q :=
  congrArg (fun s => f s.2) e

def delay (F : TFun C C) {S U} (i : IsoA U (F S)) (X : C) :
    IsoA (U ⊗ₒ F X) (F (S ⊗ₒ X)) :=
  ((tRight _).iso i).trans (F.mul _ _)

lemma delay_inter {S U} (i : IsoA U (F S))
    {a : Mor S S} {b : Mor U U} (e : b ≫ₐ i.hom = i.hom ≫ₐ F.map a)
    {X Y} (f : Mor X Y) :

    b ⊗ₐ F.map f ≫ₐ (delay F i Y).hom =
      (delay F i X).hom ≫ₐ F.map (a ⊗ₐ f) := by
  change _ ≫ₐ i.hom ▷ₐ _ ≫ₐ (F.mul _ _).hom =
    (i.hom ▷ₐ _ ≫ₐ (F.mul _ _).hom) ≫ₐ _
  rw [Mor.seq_assoc (i.hom ▷ₐ _), ← F.mul_nat,
    ← Mor.seq_assoc, tMap_seq_tMap, e, Mor.seq_aid,
    ← Mor.seq_assoc (i.hom ▷ₐ _), tMap_seq_tMap, Mor.aid_seq]

lemma delay_code (J : TFun A C) (m : P.EmbOver F P) {S U} (i : IsoA U (F S))
    {a : Mor S S} {b : Mor U U} (e : b ≫ₐ i.hom = i.hom ≫ₐ F.map a) :
    P.map (delay F i _).inv (m (code P J a)) =
      code P (J.seq F) b := by
  have t : key (J.seq F) b ≫ₐ (delay F i (J (tUnit A))).hom =
      (delay F i (J (fork A))).hom ≫ₐ F.map (key J a) := by
    rw [key, key, Mor.sub_seq, F.map_sub, Mor.seq_sub]
    have h : aid U ≫ₐ i.hom = i.hom ≫ₐ F.map (aid S) := by simp
    exact congrArg₂ _ (delay_inter i e _) (delay_inter i h _)
  rw [code, m.app_pre, m.app_bot]
  have d := square_pre P.toPP _ _ t ⊥
  rw [P.toPP.map_bot] at d
  rw [← d, P.toPP.map_inv_hom]
  rfl


lemma Tag.map {d} {z : Tuple Λ C} (h : Tag G J d z) (m : P.EmbOver F P)
    (f : T.EmbOver F T) (e : J.seq F = J')
    (r : ∀ t, ∃ (s : R.Chart) (i : IsoA (K.bat s) (F (K.bat t))),
      ∀ {X} (p : P.pred (K.bat t ⊗ₒ X)),
        f (G.close t p) = G.close s (P.map (delay F i X).inv (m p))) :
    Tag G J' (fun l => tuck f e (d l)) (z.map F.toAF) := by
  subst e
  obtain ⟨t,a,h,a'⟩ := h
  obtain ⟨s,i,r⟩ := r t
  let b l := i.hom ≫ₐ F.map (a l) ≫ₐ i.inv
  have hb (l) : b l ≫ₐ i.hom = i.hom ≫ₐ F.map (a l) := by simp [b]
  refine ⟨s, b, same_trans (same_map h F.toAF) (same_symm ⟨i, hb⟩), fun l => ?_⟩
  change _ = f (X := J (fork A)) (d l)
  rw [← a' l, r, delay_code _ _ _ (hb l)]

end Map


variable {D : Ac.{0}} [Abel D] [Measured D]

lemma same_test (J : TFun A C) (i : AF C D)
    {z z' : Tuple Λ C} (e : z.Same z')
    {ι : Type} [Fintype ι] (w : ι → List Λ) {X Y : A} (f : ι → Mor X Y) :
    (len D).rk (i.map (z.test J w f)) = (len D).rk (i.map (z'.test J w f)) := by
  obtain ⟨l,h⟩ := e
  have g (v : List Λ) : z.word v ≫ₐ l.hom = l.hom ≫ₐ z'.word v := by
    induction v with
    | nil => simp [Tuple.word]
    | cons t v ih =>
      rw [Tuple.word, Tuple.word, Mor.seq_assoc, ih, ← Mor.seq_assoc, h, Mor.seq_assoc]
  have sq : z.test J w f ≫ₐ l.hom ▷ₐ J Y =
      l.hom ▷ₐ J X ≫ₐ z'.test J w f := by
    rw [Tuple.test, Tuple.test, Mor.seq_sum, Mor.sum_seq]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [tMap_seq_tMap, g, tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid]
  have a : (i.map (l.hom ▷ₐ J Y)).Monic := (i.iso ((tRight _).iso l)).hom_monic
  have b : (i.map (l.hom ▷ₐ J X)).Epic := (i.iso ((tRight _).iso l)).hom_epic
  rw [← (len D).rk_seq_monic _ a, ← i.map_seq, sq, i.map_seq,
    (len D).rk_epic_seq b]


variable [Tensor D] [TensorMeasured D] {i : TFun C D} {H : i.wireSys.Amplifier K T}
    {E : Ac.{0}} [Abel E] [Measured E] {F : AF A E}

lemma Tag.test {d} {z : Tuple Λ C}
    (tag : Tag H J d z)
    (w : TensorPP F.pp.toRawPP)
    (m : (T.pull J).Hom F.pp)
    (c : (T.pull J).ten.Compat w m)
    (r : ∀ {X} (p : (T.pull J).pred X), (len E).sb (m p) = rk p) :
    ∃ u, (∀ l, m (d l) = F.graphSb (X := tUnit A) (Y := tUnit A) (u l)) ∧
      ∀ {ι : Type} [Fintype ι] (v : ι → List Λ) {X Y : A} (f : ι → Mor X Y),
        (len E).rk (play w.active u v f) =
          i.wireSys.len.rank (z.test J v f) := by
  obtain ⟨t,a,h,a'⟩ := tag
  let slot : (cell i.wireSys J (H.small t)).Emb (T.pull J) :=
    (H.hide t).pull J
  have cm : (cell i.wireSys J (H.small t)).ten.Compat w (m.comp slot.toHom) := by
    intro Y X p
    rw [RawPP.Hom.comp_app, slot.app_cyl]
    exact c Y _
  obtain ⟨u,g,t⟩ := cell_play w (H.small t) _ cm
    (fun {_} p => (r _).trans (slot.rk_app p)) a
  refine ⟨u,fun l => ?_, fun v X Y f => ?_⟩
  · rw [← a' l]
    exact g l

  · rw [t, ← same_test J i.toAF h]
    exact (i.toAF.ppLength_rank _ _).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Pins
