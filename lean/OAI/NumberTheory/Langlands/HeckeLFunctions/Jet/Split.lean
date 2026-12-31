module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Pane
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.RankLaws

/-!
# Rectangles on split inputs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
variable {C : Ac.{0}} [Tensor C] {S : Scope C} {H K X Y U V : C}
  (L : S.sys.Loader S.sys H) (M : S.sys.Loader S.sys K)

def transverse (X : C) (q : S.Cut (K ⊗ₒ Y)) : S.Cut (K ⊗ₒ X ⊗ₒ Y) :=
  S.sys.pre (K ◁ₐ (tBraid X Y).hom) (S.sys.ten.cyl12 X q)

theorem pane_split (p : S.Cut (H ⊗ₒ X)) (q : S.Cut (K ⊗ₒ Y))
    (hp : M.cut p = S.sys.ten.lcyl K p) (hq : L.cut q = S.sys.ten.lcyl H q) :
    pane L M (S.sys.ten.cyl12 Y p) (transverse X q) =
      S.sys.map (weave H K X Y).hom (S.sys.ten.rect p q) := by
  rw [pane, M.weave_cyl p hp, transverse, L.pre, L.weave_cyl q hq, TensorPP.rect,
    S.sys.map_hom_inf, ← S.sys.pre_seq]
  refine congrArg (_ ⊓ ·) ?_
  change S.sys.pre (turn H K X Y).hom _ = _
  rw [← TensorPP.braid_lcyl, ← S.sys.map_seq, ← weave_turn, S.sys.map_seq]
  rw [← S.sys.map_inv, ← S.sys.map_seq, IsoA.hom_inv, S.sys.map_aid]

def beam (f : S.A U V) : S.Cut V := (S.val f).range

def stack (f : S.A U X) (g : S.A V Y) : S.A (U ⊗ₒ V) (X ⊗ₒ Y) := f ⊗ₐ g

lemma stack_beam (f : S.A U X) (g : S.A V Y) :
    beam (stack f g) = S.sys.ten.rect (beam f) (beam g) := by
  rw [S.F.wireSys_rect]
  unfold beam
  rw [stack, S.val_tensor, STFun.tm, (S.F.mul U V).inv_epic.range_seq, Mor.range_seq, Mor.range_tensor]

variable {Z : C} (i : Mor Z (U ⊗ₒ V)) (f : S.A U (H ⊗ₒ X)) (g : S.A V (K ⊗ₒ Y))

def band : S.A Z (K ⊗ₒ H ⊗ₒ X ⊗ₒ Y) :=
  S.i.map i ≫ₐ stack f g ≫ₐ S.i.map (weave H K X Y).hom

lemma band_beam (hi : IsoA Z (U ⊗ₒ V)) :
    beam (band hi.hom f g) =
      S.sys.map (weave H K X Y).hom (S.sys.ten.rect (beam f) (beam g)) := by
  change ((S.F.iso hi).hom ≫ₐ S.val (stack f g) ≫ₐ
    S.F.map (weave H K X Y).hom).range = _
  rw [(S.F.iso hi).hom_epic.range_seq, Mor.range_seq, ← stack_beam]
  rfl

def dark (f : S.A U V) : ℝ := (len S.D).sb (S.val f).ker

lemma dark_eq (f : S.A U V) : dark f + rk (beam f) = S.sys.mass U := by
  rw [S.mass]
  exact (len S.D).ker_add_rk _

lemma dark_nonneg (f : S.A U V) : 0 ≤ dark f := (len S.D).sb_nonneg _

theorem band_dark (hi : IsoA Z (U ⊗ₒ V)) :
    dark (band hi.hom f g) ≤ dark f * S.sys.mass V + S.sys.mass U * dark g := by
  have mass : S.sys.mass Z = S.sys.mass (U ⊗ₒ V) := by
    rw [S.mass, S.mass]
    exact (len S.D).iso (S.F.iso hi)
  have map {X Y} (e : IsoA X Y) (p : S.Cut X) : rk (S.sys.map e.hom p) = rk p :=
    (len S.D).sb_push_monic (S.F.iso e).hom_monic _
  have h := dark_eq (band hi.hom f g)
  rw [band_beam, mass, S.sys.mass_tensor, map, S.sys.rk_rect, ← dark_eq f, ← dark_eq g] at h
  rw [← dark_eq f, ← dark_eq g]
  linarith [mul_nonneg (dark_nonneg f) (dark_nonneg g)]

lemma stack_seq {A B} (u : S.A X U) (v : S.A U A) (a : S.A Y V) (b : S.A V B) :
    stack (u ≫ₐ v) (a ≫ₐ b) = stack u a ≫ₐ stack v b :=
  (tMap_seq_tMap u a v b).symm

theorem band_nat (c : L.Commute M)
    {U' V' Z' : C}
    (j : Mor Z' (U' ⊗ₒ V')) (f' : S.A U' (H ⊗ₒ X)) (g' : S.A V' (K ⊗ₒ Y))
    (z : Mor Z Z') (u : Mor U U') (v : Mor V V')
    (x : S.A X X) (y : S.A Y Y)
    (hz : z ≫ₐ j = i ≫ₐ u ⊗ₐ v)
    (hf : S.i.map u ≫ₐ f' = f ≫ₐ L.arr x)
    (hg : S.i.map v ≫ₐ g' = g ≫ₐ M.arr y)
    (hx : L.Still M x) (hy : M.Still L y) :
    S.i.map z ≫ₐ band j f' g' = band i f g ≫ₐ L.comb M (stack x y) := by
  have w : stack (L.arr x) (M.arr y) ≫ₐ S.i.map (weave H K X Y).hom =
      S.i.map (weave H K X Y).hom ≫ₐ L.comb M (stack x y) :=
    L.weave_both M c x y hx hy
  have uv : S.i.map (u ⊗ₐ v) = stack (S.i.map u) (S.i.map v) := S.i_tensor ..
  rw [band, band, ← Mor.seq_assoc, ← AF.map_seq, hz, AF.map_seq, uv, Mor.seq_assoc,
    ← Mor.seq_assoc (stack ..), ← stack_seq, hf, hg, stack_seq, Mor.seq_assoc (stack ..), w]
  simp only [Mor.seq_assoc]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
