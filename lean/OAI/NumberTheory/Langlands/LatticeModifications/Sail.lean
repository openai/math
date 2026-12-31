module

public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Clasp.Idem
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Sailing by range
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Heart.Clasp

open scoped Ac

private lemma by_range {C : Ac} [Abel C] [Measured C] {X Y : C} {f f' : Mor X Y}
    {g : Mor Y X} (h : f ≫ₐ g = aid _) (k : f.range = f'.range) :
    (f' ≫ₐ g).IsIso ∧ (f' ≫ₐ g) ≫ₐ f = f' := by
  constructor
  · have e : (f' ≫ₐ g).Epic := Mor.epic_iff_range.mpr (by
      rw [Mor.range_seq,← k,← Mor.range_seq,h,Mor.range_aid])
    rw [(len_faithful C).isIso_iff,(len C).rk_epic e]
    exact ⟨rfl,rfl⟩
  · have e : f'.range ≤ (g ≫ₐ f - aid _).ker := by
      rw [← k,Mor.range_le_ker_iff,Mor.seq_sub,Mor.seq_aid,← Mor.seq_assoc,h,Mor.aid_seq,
        sub_self]
    rwa [Mor.range_le_ker_iff,Mor.seq_sub,Mor.seq_aid,← Mor.seq_assoc,sub_eq_zero] at e

variable [Serre.Available.{0}]
  {I : Type} {U : UFrame I} {H : I → Heart} {C : Ac.{0}} [Abel C]
  {E : AF C (step U H).C} {X Y : C} {X' Y' : ∀ i, (H i).C}
  {x : Clasp E X X'} {y : Clasp E Y Y'}
  {f : Mor X Y} {f' : ∀ i, Mor (X' i) (Y' i)}

lemma Tints.sail (t : y.Tints f.range (fun i => (f' i).range))
    {g : Mor Y X} {g'} (r : y.Rel x g g') (h : f ≫ₐ g = aid _) (e : E.Exact) :
    x.Sail y f (fun i => f' i ≫ₐ g' i) f' := by
  rw [tint_range x y e,(plan U H).sub_range x.obj y.obj] at t
  have s := by_range (g := y.map x g') (by rw [r,← lift_seq,h,lift_aid]) t
  constructor
  · rw [map_seq x y]
    exact s.1
  · rw [map_seq x y]
    exact s.2

lemma Sail.tints {p} (h : x.Sail y f p f') (e : E.Exact) :
    y.Tints f.range (fun i => (f' i).range) := by
  rw [tint_range x y e,(plan U H).sub_range x.obj y.obj]
  change _ = (x.map y f').range
  rw [← h.eq,h.isIso.epic.range_seq]

omit [Abel C] in
lemma Sail.sum2 {p} {g g'} (h : x.Sail y f p f') (k : x.Sail y g p g') :
    x.Sail y (f + g) p (fun i => f' i + g' i) :=
  ⟨h.isIso,by rw [map_add,lift_add,Mor.seq_add,h.eq,k.eq]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Heart.Clasp

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lens

open scoped Ac
open Filter

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
  {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
  {X Y : B.N} {X' Y' : ∀ i, (B' i).N} (L : Lens e U e')
variable {L} {x : L.Cross X X'} {y : L.Cross Y Y'}
  {f : B.Arr X Y} {f' : ∀ i, (B' i).Arr (X' i) (Y' i)}
  {p : ∀ i, (B' i).Arr (X' i) (X' i)}

lemma Sail.sum2 {g g'} (h : L.Sail x y f p f') (k : L.Sail x y g p g') :
    L.Sail x y (f + g) p (fun i => f' i + g' i) := by
  simpa only [sail_iff,Bench.Eye.map_add] using h.clasp.sum2 k.clasp

lemma Sail.selfDenom (h : L.Sail x y f p f') : L.Sail x x (aid _) p p := by
  rw [sail_iff,Bench.Eye.map_aid]
  exact ⟨h.clasp.isIso,by rw [Heart.Clasp.lift_aid,Mor.seq_aid]⟩

lemma sail_of_range
    (t : (L.clasp y).Tints (e.map f).range (fun i => ((e' i).map (f' i)).range))
    {g : B.Arr Y X} {g'} (h : L.Rel y x g g') (k : f ≫ₐ g = aid _) :
    L.Sail x y f (fun i => f' i ≫ₐ g' i) f' := by
  simp only [sail_iff,Bench.Eye.map_seq]
  exact t.sail h.clasp (by rw [← e.map_seq,k,e.map_aid]) L.scales.exact

lemma Sail.changeTarget {g' : ∀ i, (B' i).Arr (X' i) (Y' i)}
    (h : L.Sail x y f p f') (k : ∀ᶠ i in U.f, f' i = g' i) :
    L.Sail x y f p g' := by
  rw [sail_iff]
  exact ⟨h.clasp.isIso,h.clasp.eq.trans ((Heart.plan U H').map_congr_ae _ _
    (k.mono fun _ hi => congrArg _ hi))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lens
