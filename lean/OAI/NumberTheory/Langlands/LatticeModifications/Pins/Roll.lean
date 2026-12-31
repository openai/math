module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Nova
public import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Weft
public import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Cell
public import OAI.NumberTheory.Langlands.RawPP.Free
public import OAI.NumberTheory.Langlands.WireSys.OfCategory
import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Expose
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.PP.CutsBasic
import Mathlib.Tactic.Choose

/-!
# Rolling out a pack of cells

A system with battery slots (full amplification) of a nova embeds in
a roll of single cells in B. Slot operators land on specific operators
on these cells; the latter satisfy the nova filtration conclusions.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pins

open CategoryTheory.Langlands

open scoped Ac
open ActionA Probability.Langlands.Amal Filter

variable {A B C : Ac.{0}} [Tensor A] [Tensor B] [Tensor C] {Λ : Type}
    {Γ : Store.{0}} {R : ChartBook Γ} {K : PackOn R C} {P T : WireSys C}

open WireSys

/-- Tagged slot operator: lives on a single chart. -/
@[expose] public def Tag (G : P.Amplifier K T) (J : TFun A C)
    (d : Λ → (T.pull J).pred (fork A)) (z : Tuple Λ C) : Prop :=
  ∃ (t : R.Chart) (g : Λ → Mor (K.bat t) (K.bat t)), z.Same ⟨_,g⟩ ∧
    ∀ l, G.close t (code P J (g l)) = d l

/-- Intertwining on outer factor for graph writing. -/
public lemma key_inter (J : TFun A C) {X Y : C} {a : Mor X X} {b : Mor Y Y} {f}
    (e : a ≫ₐ f = f ≫ₐ b) :
    key J a ≫ₐ f ▷ₐ J (tUnit A) =
      f ▷ₐ J (fork A) ≫ₐ key J b := by

  simp only [key, Mor.sub_seq, Mor.seq_sub, tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid, e]

lemma key_left (J : TFun A C) {X : C} (a : Mor X X) (S : C) :
    S ◁ₐ key J a ≫ₐ (tAssoc ..).inv =
      (tAssoc ..).inv ≫ₐ key J (S ◁ₐ a) := by
  apply (tAssoc S X (J (fork A))).hom_isIso.cancel_left.mp
  rw [IsoA.hom_inv_seq]
  have h :
      key J (S ◁ₐ a) ≫ₐ (tAssoc ..).hom =
        (tAssoc ..).hom ≫ₐ S ◁ₐ key J a := by
    rw [key, key, Mor.sub_seq, tAssoc_nat, ← tMap_aid S X,
      tAssoc_nat, tMap_sub, Mor.seq_sub]
  rw [← Mor.seq_assoc, ← h, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]

lemma install (J : TFun A C) {s t u} (e : R.Split s t u)
    {a : Mor (K.bat t) (K.bat t)} {b : Mor (K.bat u) (K.bat u)}
    (h : K.bat s ◁ₐ a ≫ₐ (K.join e).hom = (K.join e).hom ≫ₐ b) :
    K.install P e (code P J a) = code P J b := by
  have l : K.bat s ◁ₐ key J a ≫ₐ (K.prepend e _).hom =
      (K.prepend e _).hom ≫ₐ key J b := by
    change _ ≫ₐ (tAssoc ..).inv ≫ₐ (K.join e).hom ▷ₐ _ =
      ((tAssoc ..).inv ≫ₐ (K.join e).hom ▷ₐ _) ≫ₐ _
    rw [← Mor.seq_assoc, key_left, Mor.seq_assoc, key_inter J h,
      ← Mor.seq_assoc]

  rw [PackOn.install, code, TensorPP.lcyl_pre, TensorPP.lcyl_bot,
    square_pre P.toPP _ _ l, P.toPP.map_bot]
  rfl

variable {G : P.Amplifier K T} {J : TFun A C}

lemma Tag.high {d z} (h : Tag G J d z) :
    ∀ᶠ u in R.tails, ∃ (s : R.Chart) (g : Λ → Mor (K.bat u) (K.bat u)),
      (z.right (K.bat s)).Same ⟨_,g⟩ ∧
      ∀ l, G.close u (code P J (g l)) = d l := by
  obtain ⟨t,a,⟨i,hi⟩,hd⟩ := h
  filter_upwards [R.eventually_le t] with u hu
  obtain ⟨s, e⟩ := R.exists_prefix hu
  let w := K.join e
  let g l := w.inv ≫ₐ K.bat s ◁ₐ a l ≫ₐ w.hom
  have hh (l) : K.bat s ◁ₐ a l ≫ₐ w.hom = w.hom ≫ₐ g l :=
    (IsoA.hom_inv_seq ..).symm
  let f := (tBraid z.obj (K.bat s)).trans
    ((((tLeft _).iso i)).trans w)
  refine ⟨s,g,⟨f,?_⟩,?_⟩
  · intro l
    have h₁ : z.op l ≫ₐ i.hom = i.hom ≫ₐ a l := hi l
    change z.op l ▷ₐ K.bat s ≫ₐ (tBraid ..).hom ≫ₐ _ ◁ₐ i.hom ≫ₐ w.hom =
      ((tBraid ..).hom ≫ₐ _ ◁ₐ i.hom ≫ₐ w.hom) ≫ₐ g l

    rw [← Mor.seq_assoc, tBraid_nat, Mor.seq_assoc, ← Mor.seq_assoc _ (_ ◁ₐ i.hom),
      ← wl_seq, h₁, wl_seq, Mor.seq_assoc _ (_ ◁ₐ a l), hh]
    simp only [Mor.seq_assoc]
  · intro l
    rw [← install J e (hh l), G.close_install, hd]


section tuple

variable {C D : Ac.{0}} {t u v : Tuple Λ C}

public lemma same_trans (a : t.Same u) (b : u.Same v) : t.Same v := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,k⟩ := b
  refine ⟨i.trans j, fun l => ?_⟩
  change _ ≫ₐ i.hom ≫ₐ j.hom = (i.hom ≫ₐ j.hom) ≫ₐ _
  rw [← Mor.seq_assoc, h, Mor.seq_assoc, k, ← Mor.seq_assoc]

public lemma same_symm (a : t.Same u) : u.Same t := by
  obtain ⟨i,h⟩ := a
  refine ⟨i.symm, fun l => i.hom_isIso.cancel_left.mp ?_⟩
  change _ ≫ₐ _ ≫ₐ i.inv = _ ≫ₐ i.inv ≫ₐ _
  rw [i.hom_inv_seq, ← Mor.seq_assoc, ← h, Mor.seq_assoc, i.hom_inv, Mor.seq_aid]

public lemma same_map (a : t.Same u) (F : AF C D) :
    (t.map F).Same (u.map F) := by
  obtain ⟨i,h⟩ := a
  refine ⟨F.iso i, fun l => ?_⟩
  change F.map _ ≫ₐ F.map i.hom = F.map i.hom ≫ₐ F.map _
  rw [← F.map_seq, h, F.map_seq]

lemma filtered_same [Abel C] (a : t.Filtered u) (b : u.Same v) : t.Filtered v := by
  cases a with
  | iso h => exact .iso (same_trans h b)
  | step h i p j l g he => exact .step h i p j l g (same_trans (same_symm b) he)

end tuple


variable [Abel A] [Measured A] [Abel B] [Measured B] [TensorMeasured B]
    {x : Tuple Λ B} {y : Tuple Λ A} {j : TFun A B}

/-- Expose tagged operators after rolling slot amplification. -/
public theorem rolling (free : P.Free) (k : Nova j x y J P) [k.U.CI] (full : G.Full) :
    ∃ (I : Type) (U : UFrame I) (_ : U.CI)
      (F : I → B) (m : ∀ i, (ofCategory B).mass (F i) = 1)
      (w : Weft U (T.pull J) (fun i => cell (ofCategory B) j (m i))),
      ∀ d c, Tag G J d (k.z c) →
        ∃ g : ∀ i, Λ → Mor (F i) (F i),
          (∀ l, w.link (d l) (fun i => label (ofCategory B) j (m i) (g i l))) ∧
          ∀ᶠ i in U.f, ∃ S : B, len B S = 1 ∧
            ((if c = 0 then x else y.map j.toAF).right S).Filtered ⟨_,g i⟩ := by
  let V : UFrame R.Chart := ⟨Ultrafilter.of R.tails⟩
  have hv : V.f ≤ R.tails := Ultrafilter.of_le _
  have m t i : (ofCategory B).mass (k.pin i (K.bat t)) = 1 := by
    rw [mass_ofCategory, k.pin_len, G.small]
  have hrk {X Y} (f : Mor X Y) :
      Tendsto (fun i => (ofCategory B).len.rank ((k.pin i).map f)) k.U.f
        (nhds (P.len.rank f)) :=
    (k.pin_limit f).congr fun i => ((len B).toPP_rank _).symm

  choose w hw using fun t =>
    expose (F := k.pin) (G.small t) (m t) free (fun _ _ f => hrk f)
  let hide t : (cell P J (G.small t)).Emb (T.pull J) := (G.hide t).pull J
  have h {X} (p : (T.pull J).pred X) : ∀ᶠ t in V.f, ∃ x, hide t x = p :=
    hv (full.eventually_close (X := J X) p)
  refine ⟨R.Chart × k.I, V.prod k.U, inferInstance,
    (fun i => k.pin i.2 (K.bat i.1)), (fun i => m i.1 i.2), roll V hide w h, ?_⟩
  intro d c hd
  have hh : ∀ᶠ t in V.f, ∃ g : Λ → Mor (K.bat t) (K.bat t),
      (∀ l, G.close t (code P J (g l)) = d l) ∧
      ∀ i, ∃ S : B, len B S = 1 ∧
        ((if c = 0 then x else y.map j.toAF).right S).Filtered
          ⟨_, fun l => (k.pin i).map (g l)⟩ := by
    refine hv (hd.high.mono fun t ht => ?_)
    obtain ⟨s,g,e,eg⟩ := ht
    refine ⟨g,eg,fun i => ?_⟩
    obtain ⟨S,hs,hf⟩ := k.filtered i c (K.bat s)
    exact ⟨S, hs.trans (G.small s), filtered_same hf (same_map e (k.pin i).toAF)⟩

  obtain ⟨g,hg⟩ := V.eventually_exists.mp hh
  refine ⟨fun i l => (k.pin i.2).map (g i.1 l), ?_, V.eventually_prod.mpr
    (hg.mono fun _ h' => Eventually.of_forall h'.2)⟩
  exact fun l => hg.mono fun t ht =>
    ⟨label P J (G.small t) (g t l), ht.1 l, hw t (g t l)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pins
