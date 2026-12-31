module

public import OAI.NumberTheory.Langlands.Low.FreshSharp
public import OAI.NumberTheory.Langlands.Low.Covers
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.Length.Recover

/-!
Given coverability by an arbitrary column, obtain coverability by an endomorphism
at every sufficiently rich battery. Use a sharp projection to align column sources.
-/

namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac
open Depths Filter Topology MeasureTheory Set

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] [TauDepth C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    (F : TFun N (FB C)) {d : ℝ} (hd : 0 < d) {X Y : N}


open Transverse

private lemma full_image (h : rank F X = rank F Y) (q : Sb (eval F d Y))
    (hq : ∀ t, (len C).profile q.obj t =
      min ((len C).profile (⊤ : Sb (eval F d X)).obj t) (rank F Y)) :
    q = ⊤ := by
  refine (len_faithful C).sb_eq le_top ?_
  have htop : (len C).sb (⊤ : Sb (eval F d X)) = (len C).sb (⊤ : Sb (eval F d Y)) := by
    rw [Length.sb_top,Length.sb_top,len_eval,len_eval,h]
  refine Eq.trans ?_ htop
  apply (len C).eq_of_profile_eq ((killed_win ..).sub q) ((killed_win ..).sub _)
  intro t _ _
  rw [hq, ← h]
  exact min_eq_left (profile_bound F _ t)

private abbrev Hit (F : TFun N (FB C)) {X} (q : Sb (eval F d X)) : Prop :=
  ∃ f : Mor X X, ((eval F d).map f).range = q

omit [Subsingleton (Eval C)] in
private theorem hit_iso {q : Sb (eval F d X)} (h : Hit F q) (e : IsoA X Y) :
    Hit F (((eval F d).map e.hom).push q) := by
  obtain ⟨f,rfl⟩ := h
  refine ⟨e.inv ≫ₐ f ≫ₐ e.hom, ?_⟩
  rw [AF.map_seq, AF.map_seq, Mor.range_seq]
  erw [((eval F d).iso e).inv_epic.range]
  rw [Mor.push_top,Mor.range_seq]

private theorem source (cover : Covers F.toAF (rank F)) (full : F.Full)
    (p : Sb (eval F d X)) :
    ∃ Y E, rank F Y = rank F X ∧ rank F E = 1 ∧
      ∃ f : Mor Y (X ⊗ₒ E), ((eval F d).map f).range = (port F hd).cyl E p := by
  obtain ⟨Y,E,r,s,g,h⟩ := cover d X p
  obtain ⟨f,hf⟩ := full (g ≫ₐ (F.mul ..).hom)
  refine ⟨Y,E,r,s,f,?_⟩
  change ((win d).map (F.map f)).range = _
  rw [hf,AF.map_seq,Mor.range_seq,h]
  rfl

private theorem range_cyl (f : Mor X Y) (Z : N) :
    ((eval F d).map (f ▷ₐ Z)).range = (port F hd).cyl Z ((eval F d).map f).range := by
  rw [← Mor.push_top, ← Mor.push_top]
  have h := (port F hd).ten.cyl_map Z f ⊤
  rw [TensorPP.cyl_top] at h
  exact h.symm

private theorem hit_cyl {q : Sb (eval F d X)} (h : Hit F q) (Z : N) :
    Hit F ((port F hd).cyl Z q) := by
  obtain ⟨f,rfl⟩ := h
  exact ⟨_,range_cyl F hd f Z⟩

private theorem fuse {E W B : N} (p : Sb (eval F d X))
    (h : Hit F ((port F hd).cyl W ((port F hd).cyl E p)))
    (j : IsoA (E ⊗ₒ W) B) :
    Hit F ((port F hd).cyl B p) := by
  suffices Hit F ((port F hd).cyl (E ⊗ₒ W) p) by
    change Hit F ((port F hd).ten.cyl B p)
    rw [← (port F hd).ten.cyl_iso j]
    exact hit_iso F this ((tLeft X).iso j)
  change Hit F ((port F hd).ten.cyl (E ⊗ₒ W) p)
  rw [← TensorPP.cyl_assoc]
  exact hit_iso F h _

variable [StarTensor C] [wt : WindowTensor C] [ab : Abel C.op]
include wt ab

private lemma align (hs : Strong (rank F)) (r : rank F X = rank F Y) (hd : 0 < d) :
    ∃ W, rank F W = 1 ∧ ∃ f : Mor (X ⊗ₒ W) (Y ⊗ₒ W),
      ((eval F d).map f).range = ⊤ := by
  obtain ⟨W,f,hw,hf⟩ := hs.project X Y
  refine ⟨W,hw,f,full_image F (X := X ⊗ₒ W)
    (by rw [(isRank F).tensor,(isRank F).tensor,r]) _ fun t => ?_⟩
  have h : rank F (Y ⊗ₒ W) = rank F Y := by rw [(isRank F).tensor,hw,mul_one]
  rw [← h] at hf
  have h' := profile_project F hd hw hf ⊤ t
  have e : (port F hd).cyl W (X := X) ⊤ = ⊤ := (port F hd).ten.cyl_top W
  rw [e,Mor.push_top] at h'
  exact h'

private lemma aligned (cover : Covers F.toAF (rank F)) (full : F.Full)
    (hs : Strong (rank F)) (p : Sb (eval F d X)) :
    ∃ B, rank F B = 1 ∧ Hit F ((port F hd).cyl B p) := by
  obtain ⟨Y,E,r,s,f,g⟩ := source F hd cover full p
  have h : rank F (X ⊗ₒ E) = rank F Y := by rw [(isRank F).tensor,s,mul_one,r]
  obtain ⟨W,w,j,k⟩ := align F hs h hd
  refine ⟨E ⊗ₒ W, by rw [(isRank F).tensor,s,w,mul_one],
    fuse F hd p (E := E) (W := W) ⟨j ≫ₐ f ▷ₐ W, ?_⟩ (.refl _)⟩
  rw [AF.map_seq,Mor.range_seq,k,Mor.push_top,range_cyl F hd,g]

public theorem fresh_cover (cover : Covers F.toAF (rank F)) (full : F.Full)
    (hs : Strong (rank F)) (p : Sb (eval F d X)) :
    ∃ W, rank F W = 1 ∧ ∀ {B Z}, IsoA B (W ⊗ₒ Z) →
      ∀ {X'} (e : IsoA (X ⊗ₒ B) X'),
      ∃ f : Mor X' X', ((eval F d).map f).range = mount F hd e p := by
  obtain ⟨W,r,h⟩ := aligned F hd cover full hs p
  exact ⟨W,r,fun j _ e =>
    hit_iso F (fuse F hd p (hit_cyl F hd h _) j.symm) e⟩

end OAI.NumberTheory.Langlands.Low
