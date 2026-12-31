module

public import OAI.NumberTheory.Langlands.WireSys.Flag
public import OAI.NumberTheory.Langlands.WireSys.Echo
public import OAI.NumberTheory.Langlands.RankEcho.EchoSpace
import OAI.NumberTheory.Langlands.WireSys.FlagOps

/-! Eventual-exact representations of flags via echoes. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WireSys.Echo
open Filter
open scoped Ac

variable {C : Ac} [Tensor C] {S T : WireSys C} [S.Complete] [T.Complete] {X Y : C}
variable {I : Type*} {l : Filter I} [CountableInterFilter l]
variable (e : S.Echo T l) (x : S.Flag X)

abbrev flag := (e.cut X).score2

lemma flag_trans (d : IsoA X Y) :
    ∀ᶠ i in l, e.flag (S.trans d x) i = T.trans d (e.flag x i) := by
  refine (e.cut Y).score2_eq _ _ fun r => ?_
  filter_upwards [e.map d.hom (x.ge r), (e.cut X).score2_ge x r] with i h g
  rw [ge_trans, ge_trans, g, h]

lemma flag_rcyl (Y : C) :
    ∀ᶠ i in l, e.flag ((S.rankCyl Y).mapScore2 x) i =
      (T.rankCyl Y).mapScore2 (e.flag x i) := by
  refine RankEcho.score2_eq _ _ _ fun r => ?_
  filter_upwards [e.cyl Y (x.ge r), (e.cut X).score2_ge x r] with i h g
  change T.ten.cyl Y _ = _
  exact (congrArg (T.ten.cyl Y) g).trans h.symm

lemma flag_lcyl (Y : C) :
    ∀ᶠ i in l, e.flag ((S.rankLCyl Y).mapScore2 x) i =
      (T.rankLCyl Y).mapScore2 (e.flag x i) := by
  refine RankEcho.score2_eq _ _ _ fun r => ?_
  filter_upwards [e.lcyl Y (x.ge r), (e.cut X).score2_ge x r] with i h g
  exact (congrArg (T.ten.lcyl Y) g).trans h.symm

lemma tensor_eq [S.Independent] (y : S.Flag Y) :
    S.tensor x y = (S.rankCyl Y).mapScore2 x + (S.rankLCyl X).mapScore2 y := by
  apply S.flag_ext'
  rw [score_tensor, IndepPair.tensor]
  rfl

lemma flag_tensor [S.Independent] [T.Independent] (y : S.Flag Y) :
    ∀ᶠ i in l, e.flag (S.tensor x y) i = T.tensor (e.flag x i) (e.flag y i) := by
  filter_upwards [RankEcho.score2_add (e.cut (X ⊗ₒ Y))
    ((S.rankCyl Y).mapScore2 x) ((S.rankLCyl X).mapScore2 y),
    e.flag_rcyl x Y, e.flag_lcyl y X] with i h a b
  rw [tensor_eq, tensor_eq]
  exact h.trans (congrArg₂ (·+·) a b)

end OAI.NumberTheory.Langlands.WireSys.Echo
