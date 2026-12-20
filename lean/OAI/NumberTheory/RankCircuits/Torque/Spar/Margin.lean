module

public import OAI.NumberTheory.RankCircuits.Torque.Relay.Carry

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Pas


namespace Port
variable {S A : Type*}
abbrev Margin (x : Port S A) (s : S) :=
  {t : S // x.get t = x.get s}

def margin (x : Port S A) (s) : Port S (x.Margin s) where
  get i := ⟨x.put i (x.get s),by simp⟩
  put i t := x.put t.1 (x.get i)
  put_get _ := by simp
  put_put _ _ _ := by simp
  get_put _ t := by
    apply Subtype.ext
    show x.put (x.put t.val _) (x.get s) = t.val
    simp [← t.property]

lemma margin_orth (x : Port S A) (s) : x.Orth (x.margin s) where
  free _ _ := by apply Subtype.ext; exact x.put_put ..
  other _ _ := x.get_put ..
  put _ _ _ := by simp [margin]

end Port

variable {S A I : NSA.Obj.{0}}

@[internal] def Margin (x : HP S A) (s : S) : NSA.Obj :=
  ★(x.Margin s)

@[internal] def margin (x : HP S A) (s : S) : HP S (Margin x s) :=
  ★(x.margin s)

lemma margin_orth (x : HP S A) (s : S) : hpOrth x (margin x s) := by
  standardize; exact x.margin_orth s

instance (x : HP S A) (s : S) : Nonempty (Margin x s) := ⟨margin x s s⟩

@[internal] def Margin.val {x : HP S A} {s} (i : Margin x s) : S := ★(i.val)


instance [HIdx S] (x : HP S A) (s : S) : HIdx (Margin x s) :=
  ⟨★ᵢ[S](Fintype.ofFinite _), ★(Classical.typeDecidableEq _)⟩

lemma hpFree.margin_at {x : HP S A} {f : S ⟶ᵢ I} (h : hpFree x f) {s} (i : Margin x s) :
    Pas.atPort (margin x s) f i = iconst _ (f (Margin.val i)) := by
  standardize with h; funext t; exact h i.val (x.get t)
