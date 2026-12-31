module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.Sandwich
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.IndepPair.ScoreTensor

/-!
# Static sandwiches lift to tables
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue

open GaloisReciprocity

variable {K : Sky} {S : Static} {F : Surface K S}
  {X Y : Shape K} {ι : Type} [Fintype ι]
  {A B : Alphabet}

namespace TwinBand

variable {W : Screen S} {l u : S.Cut B}

theorem iSup {α : Type*} {x : α → W.Cut A} {y : α → W.Cut (A.prod B)}
    (h : ∀ i, TwinBand W (x i) (y i) l u) :
    TwinBand W (⨆ i, x i) (⨆ i, y i) l u := by
  constructor
  · rw [W.st_push]
    let p := W.registers (Port.apart A B)
    change p.rect _ l ≤ _
    rw [p.iSup_rect]
    refine iSup_mono (fun i ↦ ?_)
    have e := (h i).1
    rw [W.st_push] at e
    exact e
  · refine iSup_le (fun i ↦ (h i).2.trans (sup_le_sup ?_ le_rfl))
    exact (W.pushHom _).monotone (le_iSup x i)

theorem st (W : Screen S) {x : S.Cut A} {y : S.Cut (A.prod B)}
    (h : TwinBand S.screen x y l u) :
    TwinBand W (W.st x) (W.st y) l u := by
  rw [TwinBand, ← W.st_push, Band, ← W.st_inf, ← W.st_sup]
  exact ⟨Surface.Stair.mono_st _ _ h.1, Surface.Stair.mono_st _ _ h.2⟩

theorem into (hf : F.SlotLaw) (m : Y.Starts X)
    {x : (F.slot Y).Cut A} {y : (F.slot Y).Cut (A.prod B)}
    (h : TwinBand (F.slot Y) x y l u) :
    TwinBand (F.slot X) (F.into m x) (F.into m y) l u := by
  rw [TwinBand, ← hf.into_push]
  constructor
  · rw [inf_comm, hf.inf_into, Beam.cut_st, inf_comm]
    exact hf.into_mono m h.1
  · refine (hf.into_mono m h.2).trans ?_
    rw [hf.into_sup]
    exact sup_le_sup le_rfl ((hf.into_le ..).mpr (Beam.cut_st ..).ge)

theorem table (hf : F.SlotLaw) (G : Grid X ι)
    {d : ι → S.Flag A} {e : ι → S.Flag (A.prod B)}
    (h : ∀ i t, TwinBand S.screen ((d i).ge t) ((e i).ge t) l u) :
    TwinBand (F.slot X) (G.table F d) (G.table F e) l u := by
  refine iSup (fun i ↦ into hf _ (iSup (fun t ↦ ?_)))
  rw [Surface.Stair.early_rect hf, Surface.Stair.early_rect hf]
  exact into hf _ ((h i t).st _)

end TwinBand

private theorem push_iSup {W : Screen S} (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) {α : Type*}
    (x : α → W.Cut A) : W.push p (⨆ i, x i) = ⨆ i, W.push p (x i) :=
  (W.pushHom p).map_iSup x

theorem push_table (hf : F.SlotLaw) (G : Grid X ι)
    (d : ι → S.Flag A) (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) :
    (F.slot X).push p (G.table F d) = G.table F (fun i ↦ S.run p (d i)) := by
  simp only [Grid.table, Surface.stair, Surface.Stair.early_rect hf, push_iSup, ← hf.into_push,
    ← Screen.st_push, Rack.ge_run]

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue
