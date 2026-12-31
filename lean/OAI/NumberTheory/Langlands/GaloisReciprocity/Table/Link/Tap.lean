module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Link
import OAI.NumberTheory.Langlands.CutsModel
import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal

/-!
# PP graph of a projection
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Link
open scoped Ac
variable {C : Ac.{0}} {S T : RankPP C} {X Y : C}

/-- The graph of projecting onto b along c, restricting inputs to a. -/
def tap (a b c : S.pred X) : Double S X :=
  S.pre bip.fst a ⊓ S.pre bip.snd b ⊓ S.pre (bip.fst - bip.snd) c

variable {a a' b c : S.pred X}

lemma tap_map (f : S.Emb T) : f (tap a b c) = tap (f a) (f b) (f c) := by
  simp only [tap, f.app_inf, f.app_pre]

lemma tap_mono (h : a ≤ a') : tap a b c ≤ tap a' b c :=
  inf_le_inf (inf_le_inf (mono_pre _ h) le_rfl) le_rfl

lemma tap_fst : S.map bip.fst (tap a b c) = a ⊓ (b ⊔ c) := by
  simp [tap, pp_chase]
  intro x
  constructor
  · rintro ⟨y,⟨hx,hy⟩,hc⟩
    exact ⟨hx,y,hy,_,hc,by simp⟩
  · rintro ⟨hx,y,hy,z,hz,rfl⟩
    exact ⟨y,⟨hx,hy⟩,by simpa⟩

lemma tap_snd : S.map bip.snd (tap a b c) = (a ⊔ c) ⊓ b := by
  simp [tap, pp_chase]
  intro y
  constructor
  · rintro ⟨x,⟨hx,hy⟩,hc⟩
    exact ⟨⟨x,hx,_,S.model.neg_mem hc,by simp⟩,hy⟩
  · rintro ⟨⟨x,hx,z,hz,rfl⟩,hy⟩
    exact ⟨x,⟨hx,hy⟩,by simpa⟩

lemma tap_kernel (d : Disjoint b c) : tap a b c ⊓ S.pre bip.fst ⊥ = ⊥ := by
  simp [tap, pp_chase]

  intro x y
  constructor
  · rintro ⟨⟨⟨-,hb⟩,hc⟩,rfl⟩
    have : S.model.mem (b ⊓ c) y := (S.model.mem_inf ..).mpr ⟨hb,by simpa using hc⟩
    rw [d.eq_bot,S.model.mem_bot] at this
    exact ⟨rfl,this⟩
  · rintro ⟨rfl,rfl⟩
    simp

lemma tap_rank (h : IsCompl b c) : rk (tap a b c) = rk a := by
  have e := S.len.map_of_inf_eq_bot _ (tap a b c) (tap_kernel h.disjoint)
  rw [tap_fst,h.sup_eq_top,inf_top_eq] at e
  exact e.symm

lemma Cable.tap_turn {g : Double S X} (k : Cable g) (h : IsCompl b c)
    (hg : tap a b c ≤ g) {x} (hx : x ≤ a) :
    k.turn x = (x ⊔ c) ⊓ b := by
  have := k.turn_graph ((tap_mono hx).trans hg)
  rwa [tap_fst,h.sup_eq_top,inf_top_eq,tap_snd] at this

end Link

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
