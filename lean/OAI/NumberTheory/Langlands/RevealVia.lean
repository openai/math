module

public import OAI.NumberTheory.Langlands.Recording.Reveal.RevealCut
public import OAI.NumberTheory.Langlands.AF.SubVia
import OAI.NumberTheory.Langlands.AFBasic

/-! # Transport reveal cuts through exact functors -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac
open bipro

namespace AF

variable {C D : Ac} (f : AF C D) {S : Type*} [Finite S]
    {X : S → C} {Y : S → D} (e : ∀ s, IsoA (f (X s)) (Y s))

/-- Sectorwise comparison. -/
def biproVia : IsoA (f (bipro X)) (bipro Y) :=
  (f.biproIso X).trans (bipro.iso e)

lemma biproVia_refl (X : S → C) :
    f.biproVia (X := X) (fun _ => .refl _) = f.biproIso X := by
  apply IsoA.ext
  simp [biproVia]

lemma biproVia_proj (s : S) :
    f.Carries (f.biproVia e) (e s) (proj X s) (proj Y s) := by
  simp [Carries, biproVia]

lemma biproVia_incl (s : S) :
    f.Carries (e s) (f.biproVia e) (incl X s) (incl Y s) := by
  simp [Carries, biproVia]

lemma via_of_proj {W : C} {Z : D} {i : IsoA (f W) Z}
    {a : Mor W (bipro X)} {b : Mor Z (bipro Y)}
    (h : ∀ s, f.Carries i (e s) (a ≫ₐ proj X s) (b ≫ₐ proj Y s)) :
    f.Carries i (f.biproVia e) a b := by
  refine ext_in fun s => ?_
  rw [Mor.seq_assoc, ← (f.biproVia_proj e s).comm, ← Mor.seq_assoc, ← map_seq,
    (h s).comm, Mor.seq_assoc]

lemma via_of_incl {W : C} {Z : D} {i : IsoA (f W) Z}
    {a : Mor (bipro X) W} {b : Mor (bipro Y) Z}
    (h : ∀ s, f.Carries (e s) i (incl X s ≫ₐ a) (incl Y s ≫ₐ b)) :
    f.Carries (f.biproVia e) i a b := by
  rw [Carries, ← (f.biproVia e).inv_isIso.cancel_left]
  refine ext_out fun s => ?_
  rw [IsoA.inv_hom_seq, ← Mor.seq_assoc, (f.biproVia_incl e s).inv_comm,
    Mor.seq_assoc, ← Mor.seq_assoc _ (f.map a), ← map_seq,
    (h s).comm, IsoA.inv_hom_seq]

variable [Abel C] [Abel D]

lemma via_prodPi (U : ∀ s, Sb (X s)) :
    f.subVia (f.biproVia e) (Sb.prodPi U) =
      Sb.prodPi (fun s => f.subVia (e s) (U s)) := by
  rw [subVia, biproVia, IsoA.trans_hom, Mor.seq_push,
    f.sub_prodPi, bipro.iso_hom, push_prodPi]
  rfl

lemma via_face (A : Set S) :
    f.subVia (f.biproVia e) (Sb.face X A) = Sb.face Y A := by
  simp only [Sb.face, via_prodPi]
  congr 1
  funext s
  split <;> simp

lemma via_head (hf : f.Exact) (U : Sb (bipro X)) (o : LinearOrder S) (s : S) :
    f.subVia (e s) (U.head o s) = (f.subVia (f.biproVia e) U).head o s := by
  rw [Sb.head, (f.biproVia_proj e s).subVia_push hf, hf.subVia_inf, via_face]
  rfl

end AF

namespace Recording.Reveal

variable {C D : Ac} (f : AF C D) {S H : Type} [Finite S] [Finite H]
    (k : Reveal S H) {X : S → C} {Y : S → D} (e : ∀ s, IsoA (f (X s)) (Y s))

abbrev fiberVia (j) : IsoA (f (k.groups X j)) (k.groups Y j) :=
  f.biproVia (fun s => e s.val)

lemma via_join :
    f.Carries (f.biproVia (k.fiberVia f e)) (f.biproVia e) (k.joinIso X).hom (k.joinIso Y).hom := by
  apply f.via_of_proj
  intro s
  obtain ⟨j,hj⟩ : ∃ j, k.key s = j := ⟨_,rfl⟩
  lift s to k.fiber j using hj
  rw [k.join_hom_proj, k.join_hom_proj]
  exact (f.biproVia_proj (k.fiberVia f e) j).seq
    (f.biproVia_proj (fun s : k.fiber j => e s) s)

lemma via_insert (j) :
    f.Carries (k.fiberVia f e j) (f.biproVia e) (k.insert X j) (k.insert Y j) :=
  (f.biproVia_incl (k.fiberVia f e) j).seq (k.via_join f e)

lemma via_select (j) :
    f.Carries (f.biproVia e) (k.fiberVia f e j) (k.select X j) (k.select Y j) :=
  (k.via_join f e).inv.seq (f.biproVia_proj ..)

lemma via_mask (j) :
    f.Carries (f.biproVia e) (f.biproVia e) (k.mask X j) (k.mask Y j) := by
  rw [← select_insert, ← select_insert]
  exact (k.via_select f e j).seq (k.via_insert f e j)

variable [Abel C] [Abel D]

lemma via_readCut (hf : f.Exact) (U : Sb (bipro X)) (j) :
    f.subVia (k.fiberVia f e j) (k.readCut U j) =
      k.readCut (f.subVia (f.biproVia e) U) j := by
  rw [readCut, readCut, f.via_head (k.fiberVia f e) hf]
  exact congrArg (fun V => Sb.head V k.order j)
    ((k.via_join f e).inv.subVia_push hf U)

lemma via_stepCut (hf : f.Exact) (U : Sb (bipro X)) :
    f.subVia (f.biproVia e) (k.stepCut U) =
      k.stepCut (f.subVia (f.biproVia e) U) := by
  refine ((k.via_join f e).subVia_push hf (Sb.prodPi (k.readCut U))).trans ?_
  simp_rw [AF.via_prodPi, k.via_readCut f e hf]
  rfl

lemma via_pathCut (hf : f.Exact) (U : Sb (bipro X)) (w : List (Reveal S H)) :
    f.subVia (f.biproVia e) (pathCut U w) =
      pathCut (f.subVia (f.biproVia e) U) w := by
  induction w with
  | nil => rfl
  | cons _ _ ih => rw [pathCut_cons, pathCut_cons, via_stepCut _ _ _ hf, ih]

end Recording.Reveal
end OAI.NumberTheory.Langlands
