module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Fork
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Mount
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate
import OAI.NumberTheory.Langlands.ClearRank
import OAI.NumberTheory.Langlands.IsRankSub.RankSubspace
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree

/-! Clear markers and fork operations. -/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity

variable {R : Arith}

theorem clear_mix {A B : R.Bundle} {x : A.Cut} {y : B.Cut}
    (hx : A.Clear x) (hy : B.Clear y)
    {P : R.G} (e : IsoA (A.tensor B).gen P) :
    ((A.tensor B).reframe e).Clear (e.hom.push (x.tensor y)) := by
  unfold Bundle.Clear at *
  have ax : A.Rational x := by rw [← Bundle.d_ne_bot, hx]; simp
  have ay : B.Rational y := by rw [← Bundle.d_ne_bot, hy]; simp
  rw [← Bundle.d_form, ← Bundle.reframe_form, Form.d_reframe_push,
    Bundle.d_form, Bundle.d_tensor ax ay, hx, hy]
  simp

private theorem sub_add {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {S : Set L} (hs : IsRankSub S) (F G : Score L)
    (hf : ∀ t, F.ge t ∈ S) (hg : ∀ t, G.ge t ∈ S) (t : ℝ) :
    (F + G).ge t ∈ S := by
  have h := hs.emb.mapScore_add (hs.descScore F hf) (hs.descScore G hg)
  rw [hs.emb_mapScore, hs.emb_mapScore] at h
  rw [← h, RankHom.ge_mapScore]
  exact hs.emb_range.subset (Set.mem_range_self _)

variable [Ambient R]

theorem clear_add {A : R.Bundle} (ha : A.Neutral)
    {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (e : RankHom L A.Cut) (F G : Score L)
    (hf : ∀ t, A.Clear (e (F.ge t))) (hg : ∀ t, A.Clear (e (G.ge t))) (t : ℝ) :
    A.Clear (e ((F + G).ge t)) := by
  rw [← RankHom.ge_mapScore, e.mapScore_add]
  exact sub_add ha.isRankSub_clear (e.mapScore F) (e.mapScore G) hf hg _

namespace Fork

variable {r : Regs finiteKit.groupoid R} {P : Stock} {t : Fork r P}

theorem neutral_core (h : t.hot.bundle.Neutral) : t.core.Neutral :=
  (h.tensor (r.neutral _)).reframe _

theorem neutral_full (h : t.hot.bundle.Neutral) : t.full.Neutral :=
  ((neutral_core h).tensor (r.neutral _)).reframe _

theorem neutral_double (h : t.hot.bundle.Neutral) : t.double.Neutral :=
  ((neutral_core h).tensor (neutral_core h)).reframe _

variable {S : Static} {M : Mount S R} {x : Fork M.r P}

theorem clear_rest (hM : M.Valid) (h : x.hot.bundle.Neutral) (y : S.Cut P.Rest) :
    x.core.Clear (M.trait (S.push (.right _ _) y)) := by
  rw [hM.push, Regs.pass_right]
  exact clear_mix h.isRankSub_clear.top_mem (hM.clear y) _

theorem clear_hot (hM : M.Valid) {y : S.Cut P.Hot}
    (hy : x.hot.bundle.Clear (M.trait y)) :
    x.core.Clear (M.trait (S.push (.left _ _) y)) := by
  rw [hM.push, Regs.pass_left]
  exact clear_mix hy (M.r.neutral _).isRankSub_clear.top_mem _

open EN in
private theorem thermal {C : Climate S} (hc : C.Valid) (A B : Alphabet) (c : ℝ) :
    C.thermal (A.prod B) c = S.run (.left A B) (C.thermal A c) +
       S.run (.right A B) (C.thermal B c) := by
  unfold Climate.thermal
  rw [← hc.embed_tens]
  let := C.G.zero
  have he := C.G.translate_prod (A := A) (B := B) 0 0 c
  rw [C.G.prod_zero] at he
  exact congrArg C.embed he

theorem clear_core_add (hM : M.Valid) (h : x.hot.bundle.Neutral)
    {F G : S.Flag P.core}
    (hf : ∀ t, x.core.Clear (M.trait (F.ge t))) (hg : ∀ t, x.core.Clear (M.trait (G.ge t)))
    (t : ℝ) : x.core.Clear (M.trait ((F + G).ge t)) :=
  clear_add (neutral_core h) (hM.hom P.core) F.toScore G.toScore hf hg t

theorem clear_thermal (hM : M.Valid) (h : x.hot.bundle.Neutral)
    {C : Climate S} (hc : C.Valid) (c : ℝ)
    (hw : ∀ t, x.hot.bundle.Clear (M.trait ((C.thermal P.Hot c).ge t))) (t : ℝ) :
    x.core.Clear (M.trait ((C.thermal P.core c).ge t)) := by
  have he : C.thermal P.core c = _ := thermal hc P.Hot P.Rest c
  rw [he]
  apply clear_core_add hM h
  · intro s
    rw [Rack.ge_run]
    exact clear_hot hM (hw s)
  · intro s
    rw [Rack.ge_run]
    exact clear_rest hM h _

end Fork

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
