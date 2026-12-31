module

public import OAI.NumberTheory.Langlands.Recording.Layers.LayersSum
public import OAI.NumberTheory.Langlands.Recording.Layers.LayersAssemble
public import OAI.NumberTheory.Langlands.Recording.Layers.LayersScore
public import OAI.NumberTheory.Langlands.IsoA.MapFlag

import OAI.NumberTheory.Langlands.Recording.Layers.LayersTotal
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.Combinatorics.Langlands.Pi

/-! Matrix calculus on layers; intertwining. -/

public section

namespace OAI.NumberTheory.Langlands.Recording.Layers
open scoped Ac
open bipro

variable {C : Ac} {L : Type} {I J : Type*} [Finite I] [Finite J]
  {X : I → C} {Y : J → C}
  {P : ∀ i, Layers (X i) L} {Q : ∀ j, Layers (Y j) L}

/-- An entrywise compatible matrix respects the summed layers. -/
lemma compatible_sum {f : Mor (bipro X) (bipro Y)}
    {g : ∀ l, Mor (bipro (fun i => (P i).obj l)) (bipro (fun j => (Q j).obj l))}
    (h : ∀ j i, (P i).Compatible (Q j) (entry f j i) (fun l => entry (g l) j i)) :
    (sum P).Compatible (sum Q) f g := by
  intro l
  choose a ha hb using (fun j i => h j i l)
  refine ⟨matrix a, ?_, ?_⟩
  · dsimp only [sum]
    exact bipro.ext fun j i => by simpa using ha j i
  · dsimp only [sum]
    exact bipro.ext fun j i => by simpa using hb j i

end OAI.NumberTheory.Langlands.Recording.Layers

namespace OAI.NumberTheory.Langlands.Recording.Layers
open scoped Ac

variable {C : Ac} {S L R : Type}
variable [Finite S] [Finite L] {X Y : S → C}
  {P : ∀ s, Layers (X s) L} {Q : ∀ s, Layers (Y s) L}

lemma compatible_assemble (r : S → L → R) {f : ∀ s, Mor (X s) (Y s)}
    {g : ∀ s l, Mor ((P s).obj l) ((Q s).obj l)}
    (h : ∀ s, (P s).Compatible (Q s) (f s) (g s)) :
    (assemble P r).Compatible (assemble Q r) (bipro.map f)
      (fun z => bipro.map (fun a : Assemble.Fiber r z => g a.1.1 a.1.2)) := by
  intro z
  choose k hk hk' using h
  refine ⟨bipro.map (fun a => k a.1.1 a.1.2), ?_, ?_⟩
  · refine bipro.ext_out fun a => ?_
    rw [← Mor.seq_assoc, incl_assemble_inc,
      ← Mor.seq_assoc (bipro.incl _ a), bipro.incl_map, Mor.seq_assoc, bipro.incl_map,
      Mor.seq_assoc, incl_assemble_inc, ← Mor.seq_assoc, hk, Mor.seq_assoc]
  · dsimp only [assemble]
    rw [bipro.map_seq_map, bipro.map_seq_map]
    exact congrArg bipro.map (funext fun a => hk' a.1.1 a.1.2)

lemma compatible_assemble_mask (P : ∀ s, Layers (X s) L)
    (r : S → L → R) (u : S → Prop) [DecidablePred u] :
    (assemble P r).Compatible (assemble P r)
      (bipro.map (fun s => if u s then aid _ else 0))
      (fun z => bipro.map (fun a : Assemble.Fiber r z => if u a.1.1 then aid _ else 0)) :=
  compatible_assemble (g := fun s _ => if u s then aid _ else 0) r (fun s l => by
    by_cases h : u s
    · exact ⟨aid _, by simp [h]⟩
    · exact ⟨0, by simp [h]⟩)

end OAI.NumberTheory.Langlands.Recording.Layers

namespace OAI.NumberTheory.Langlands.Recording.Layers.Compatible

open Combinatorics.Langlands
open scoped Ac

variable {C : Ac} [Abel C] [Measured C] {L : Type} [Finite L] [LinearOrder L]
  {X Y : C} {P : Layers X L} {Q : Layers Y L}

lemma cut_monic {f : Mor X Y} {g : ∀ l, Mor (P.obj l) (Q.obj l)}
    (h : P.Compatible Q f g) (hp : P.Valid) (hq : Q.Valid)
    (hf : f.Monic) (hg : ∀ l, (g l).Monic) (l : L) (S : Sb X) :
    (g l).push (P.cut l S) = Q.cut l (f.push S) := by
  suffices (fun k => (g k).push (P.cut k S)) = (fun k => Q.cut k (f.push S)) from congrFun this l
  refine eq_of_le_of_rk_ge (fun k => h.cut k le_rfl) ?_
  let := Fintype.ofFinite L
  rw [rk_pi, rk_pi]
  change ∑ k, (len C).sb (Q.cut k (f.push S)) ≤
    ∑ k, (len C).sb ((g k).push (P.cut k S))
  simp_rw [hq.sum_sb_cut, (len C).sb_push_monic hf,
    fun k => (len C).sb_push_monic (hg k), hp.sum_sb_cut]
  exact le_rfl

lemma intertwine [LengthComplete C] {f : IsoA X Y} {g : ∀ l, IsoA (P.obj l) (Q.obj l)}
    (h : P.Compatible Q f.hom (fun l => (g l).hom)) (hp : P.Valid) (hq : Q.Valid)
    (F : Score (Sb X)) (l : L) :
    (g l).score (P.score l F) = Q.score l (f.score F) :=
  Score.ext (funext fun t => by
    rw [IsoA.ge_score, hp.ge_score, hq.ge_score, IsoA.ge_score]
    exact h.cut_monic hp hq f.hom_monic (fun k => (g k).hom_monic) l _)

end OAI.NumberTheory.Langlands.Recording.Layers.Compatible
