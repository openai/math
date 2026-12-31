module

public import OAI.NumberTheory.Langlands.RecordingScript
import OAI.NumberTheory.Langlands.ScriptSlot
import OAI.NumberTheory.Langlands.Recording.Desk.DeskComponent
import OAI.NumberTheory.Langlands.Recording.Layers.LayersTotal
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Active reading of desk cuts

For each sector, shuffle the grading on all passive pairs with the active
page grading; across sectors, sum. The input form of this grading is
just the passive input grade ambient with one active slot, by lifted
matching. The realized grading is exactly the desk grading (up to iso).
Thus active reading follows from validity and value preservation for the
active Layers.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Recording

open scoped Ac
open Backstage Desk Equiv

namespace Script

open CategoryTheory.Langlands

variable {C M : Ac.{0}} [Tensor C] {W : Backstage C M}
    {I L S : Type} [Finite I] [LinearOrder I] [Finite S]

def parts (i : I) : Answer I L ≃ ({k // k ≠ i} → L) × L :=
  ofLex.trans ((funSplitAt i L).trans (prodComm ..))

lemma mono_parts [LinearOrder L] (i : I) : Monotone (parts (L := L) i).symm := by
  intro a b h
  obtain ⟨a,rfl⟩ := (parts i).surjective a
  obtain ⟨b,rfl⟩ := (parts i).surjective b
  rw [symm_apply_apply, symm_apply_apply]
  refine Pi.toLex_monotone (a := ofLex a) (b := ofLex b) fun k => ?_
  by_cases e : k = i
  · subst k; exact h.2
  · exact h.1 ⟨k,e⟩

variable (T : Script W I L)

abbrev leaves (l : I → L) (i : I) : W.Lift (T.desk.leaf l i) :=
  W.plain ((T.page i).source (l i))

def grade (X : C) (i : I) : Layers (pieceLift X T.pairs i).obj (Answer I L) :=
  { (Layers.prod W.act
      ((Layers.tensorAll (fun k : {k // k ≠ i} => T.desk.sheet k)).map (tLeft X))
      (T.page i)).reindex (parts i) with
    obj := fun l => (pieceLift X (T.cells (ofLex l)) i).obj
    source := fun l => (pieceLift X (T.leaves (ofLex l)) i).obj }

section

variable [Abel C] [Abel M] (hw : W.Good)

include hw

lemma shows_inc (X : C) (i : I) (l) :
    (pieceLift X (T.leaves (ofLex l)) i).Shows (pieceLift X T.pairs i)
      ((T.grade X i).inc l) (X ◁ₐ T.desk.sheets.inc l) := by
  refine shows_piece hw (T.leaves (ofLex l)) T.pairs (aid X)
    (fun k => (T.desk.sheet k).inc (ofLex l k)) i (h := (T.page i).inc (ofLex l i)) ?_
  change _ ≫ₐ (W.over _ _).hom ≫ₐ aid _ ⊗ₐ aid _ = aid _ ≫ₐ _
  erw [tMap_aid, Mor.seq_aid, Mor.aid_seq]; rfl

lemma shows_read (X : C) (i : I) (l) :
    (pieceLift X (T.leaves (ofLex l)) i).Shows (pieceLift X (T.cells (ofLex l)) i)
      ((T.grade X i).read l) (X ◁ₐ T.desk.sheets.read l) := by
  refine shows_piece hw (T.leaves (ofLex l)) (T.cells (ofLex l)) (aid X)
    (fun k => (T.desk.sheet k).read (ofLex l k)) i (h := (T.page i).read (ofLex l i)) ?_
  change _ ≫ₐ aid _ = aid _ ≫ₐ _
  erw [Mor.seq_aid, Mor.aid_seq]; rfl

lemma valid_grade [TensorExact C] [LinearOrder L] [Finite L] (h : T.Ready) (X : C) (i : I) :
    (T.grade X i).Valid :=
  ((Layers.adapted_prod hw.act_exact _ _
    ((Layers.adapted_tensorAll (fun k : {k // k ≠ i} => T.desk.sheet k)
      (fun k => (T.ready_desk h hw k).adapted)).map (tLeft_exact X)) (h i).adapted).reindex
    (parts i) (mono_parts i)).valid

end

variable (X : S → C) (p : S → Perm I) (j : I)
    (g : ∀ s, IsoA (pieceLift (X s) T.pairs ((p s).symm j)).obj (T.battery j (X s)))

def total : Layers (T.battery j (bipro X)) (Answer I L) :=
  { (Layers.sum (fun s => T.grade (X s) ((p s).symm j))).move
      ((bipro.iso g).trans ((T.battery j).biproIso X).symm) with
    obj := fun l => (T.stage X p j (ofLex l)).obj
    source := fun l => (blockLift X p (T.leaves (ofLex l)) j).obj }

variable [Abel C] [Abel M] (hw : W.Good)

variable (hg : ∀ s, (pieceLift (X s) T.pairs ((p s).symm j)).Shows (T.socket j (X s))
  (g s).hom (X s ◁ₐ (T.desk.matchIso (p s)).inv))
include hw

include hg in
lemma total_link :
    ((T.total X p j g).map W.see).Link (T.desk.layers X p) (T.socket j (bipro X)).iso
      (fun l => (T.stage X p j (ofLex l)).iso) := by
  intro l
  let D := blockLift X p (T.leaves (ofLex l)) j
  refine ⟨D.iso, ?_, ?_⟩
  · change D.Shows (T.socket j (bipro X))
      (bipro.map (fun s => (T.grade (X s) ((p s).symm j)).inc l) ≫ₐ
        (bipro.iso g).hom ≫ₐ ((T.battery j).biproIso X).inv)
      ((T.desk.layers X p).inc l)
    apply Lift.shows_of_incl
    intro s
    erw [bipro.incl_map_seq, bipro.iso_hom, bipro.incl_map_seq, AF.incl_biproIso_inv,
      T.desk.incl_inc X p l s]
    have a := (T.shows_inc hw _ _ l).seq ((hg s).seq (T.shows_socket hw j (bipro.incl X s)))
    erw [← tMap_seq, ← tMap_seq, Mor.aid_seq, Mor.aid_seq, Mor.seq_aid] at a
    exact a
  · exact Lift.shows_map (fun s => T.shows_read hw (X s) ((p s).symm j) l)

variable [TensorExact C] [LinearOrder L] [Finite L]

lemma valid_total (h : T.Ready) : (T.total X p j g).Valid :=
  (Layers.link_move (Layers.sum (fun s => T.grade (X s) ((p s).symm j)))
    ((bipro.iso g).trans ((T.battery j).biproIso X).symm)).valid
      (Layers.valid_sum _ (fun _ => T.valid_grade hw h _ _))

lemma reading (h : T.Ready) : Nonempty (T.Reading X p j) := by
  choose g hg using fun s => (T.has_match hw (p s) j (X s)).symm
  let P := T.total X p j g
  let F := T.battery j
  have hf : F.Exact := (tRight_exact _).seq (hw.act_exact.right _)
  have hp : P.Valid := T.valid_total X p j g hw h
  refine ⟨⟨fun l U => P.cut (toLex l) (F.sub U),
    fun _ _ _ hle => Mor.push_mono _ (Mor.pull_mono _ (sup_le_sup_right (F.sub_mono hle) _)),
    fun l => by rw [F.sub_bot]; exact hp.cut_bot _,
    fun l => by rw [F.sub_top]; exact hp.cut_top _,
    ?_, ?_⟩⟩
  · intro l U
    change Mor.push _ (W.see.sub (P.cut (toLex l) (F.sub U))) = _
    erw [← P.cut_map hw.see_exact, (T.total_link X p j g hw hg).cut]
    exact congrArg ((T.desk.layers X p).cut (toLex l)) ((T.shows_socket hw j U.incl).cut_range hw)
  · intro d hd U _
    have val {X Y : M} (e : IsoA X Y) : d Y = d X + d 0 :=
      hd (show ShortExactA e.hom (0 : Mor Y 0) from
        ⟨e.hom_monic, ExactA.iff_range.mpr (by rw [e.hom_epic.range, Mor.ker_zero]),
          fun _ => ⟨0, Subsingleton.elim ..⟩⟩)
    have hz : d 0 = 0 := by simpa using (val (.refl 0)).symm
    have bot (Y : M) : d (⊥ : Sb Y).obj = 0 := by
      have h0 : IsZeroA (⊥ : Sb Y).obj := IsZeroA.iff_elements.mpr fun x =>
        (Sb.incl_monic _).eq_zero.mp ((⊥ : Sb Y).incl_mem x)
      rw [val h0.isoZero.symm, hz, add_zero]
    let := Fintype.ofFinite (Answer I L)
    refine (toLex.sum_comp (fun l => d (P.cut l (F.sub U)).obj)).trans ?_
    rw [hp.sum_cut _ d (bot _) hd, val (hf.leftExact.objComp_isIso U).iso, hz, add_zero]
    rfl

end Script

public theorem canRead : CanRead := ⟨fun hw => fun T h X p j => T.reading X p j hw h⟩

end OAI.NumberTheory.Langlands.Recording
