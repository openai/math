module

public import OAI.NumberTheory.Langlands.Wires.Model.ModelRich
public import OAI.NumberTheory.Langlands.Wires.Restrict
import OAI.NumberTheory.Langlands.AbelSbBasic

/-! The subsystem defined by a model. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Wires.Model

open scoped Ac

universe u
variable {N M C : Ac.{u}} [Abel C] [Depths C] [Measured C]
  {W : Wires N C} {F : AF M N} (A : W.Model F) [W.Rich]
variable {X Y : M}

def subsystem : W.Subsystem F where
  allowed d := {
    mem := A.Good
    top := A.good_top _ d
    bot := A.good_bot _ d
    sup := Good.sup
    inf := Good.inf
    map f _ hp := Good.push hp (A.map f)
    pre f _ hq := Good.pull hq (A.map f)
  }

lemma compatible : A.subsystem.Compatible := by
  intro d e h X p
  refine ⟨fun hp => ?_, fun hp => Good.lift hp h⟩
  have hd := Good.down hp h
  rw [(W.down_epic h (F X)).push_pull] at hd
  exact hd

private lemma graph {L D : Ac} [Abel D] (G : AF L D) {U V : L} (f : Mor (G U) (G V)) :
    G.graphSb f = (G.map bip.fst ≫ₐ f - G.map bip.snd).ker := by
  ext
  simp [AF.mem_graphSb, Mor.mem_ker, sub_eq_zero]

lemma arr_iff {d} {g : Mor (W.eval d (F X)) (W.eval d (F Y))} :
    A.subsystem.Arr g ↔ A.Good (locus g) := by
  unfold Subsystem.Arr
  erw [graph]
  rfl

lemma through {f : W.Mat (F X) (F Y)} (hf : A.Ok f) :
    A.subsystem.Through f :=
  fun d => A.arr_iff.mpr (A.good_locus hf d)

lemma covers : A.subsystem.Covers := by
  rintro X d p ⟨Y,f,hf,rfl⟩
  exact ⟨Y,W.coeff f d,A.through hf d,rfl⟩

lemma embeds : A.subsystem.Embeds := by
  intro X d p h
  obtain ⟨Y,f,hf,rfl⟩ := Good.row h
  exact ⟨Y,W.coeff f d,A.through hf d,rfl⟩

lemma enough [RestrictionKit.{u}] (s : A.Supply)
    (sizes : ∀ t, 0 ≤ t → ∃ X, W.rank (F X) = t) :
    A.subsystem.Enough where
  compat := A.compatible
  covers := A.covers
  containsK := RestrictionKit.containsK_of_embeds A.compatible A.embeds
  projects := {
    has_rank := sizes
    mds_sub X Y d p h := by
      obtain ⟨f,hf,g⟩ := s.sub X Y d p h
      exact ⟨f,A.through hf,g⟩
    mds_quot X Y d p h := by
      obtain ⟨f,hf,g⟩ := s.quot X Y d p h
      exact ⟨f,A.through hf,g⟩
  }

end OAI.NumberTheory.Langlands.Wires.Model
