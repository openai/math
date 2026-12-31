module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Sonde.SondeAct
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Crew.DeskHelper
public import OAI.NumberTheory.Langlands.SessionFrame
public import OAI.NumberTheory.Langlands.Panel.Session.SessionAPI
public import OAI.NumberTheory.Langlands.Panel.EvalAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Sonde.SondeEdges
import OAI.NumberTheory.Langlands.DeskTurns
import OAI.NumberTheory.Langlands.Rudder
import OAI.NumberTheory.Langlands.ViewsBridge
import OAI.NumberTheory.Langlands.SessionTurn
import OAI.NumberTheory.Langlands.ConeSum

/-!
# Wake

Show that the desk's special flags (static, high helpers) have as
their panel images exactly the page readings. Transfer wind invariance
and the edge estimate under this geometric realization.
-/

noncomputable section
open OAI.Geometry.Langlands OAI.NumberTheory.Langlands

private lemma OAI.NumberTheory.Langlands.send_frame {X Y ι : Type*} [MetricSpace X] [Zero X] [CAT0Cone X] [CompleteSpace X]
    [MetricSpace Y] [Zero Y] [CAT0Cone Y] [CompleteSpace Y] [Fintype ι]
    {f : X → Y} (hf : Isometry f) (h0 : f 0 = 0) (x : ι → X) :
    f (frameSum x) = frameSum (f ∘ x) := by
  have hc : IsGeoCone (Set.range f) := by
    refine ⟨⟨0,h0⟩, ?_, ?_⟩
    · rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
      exact ⟨_, hf.coneAdd h0 u v⟩
    · rintro a _ ⟨u,rfl⟩
      exact ⟨_, hf.dilate h0 a u⟩
  obtain ⟨b,hb⟩ : frameSum (f ∘ x) ∈ Set.range f :=
    frameSum_mem hc hf.isClosedEmbedding.isClosed_range (fun i => ⟨_,rfl⟩)
  have h := is_frameSum (f ∘ x)
  rw [← hb] at h ⊢
  apply congrArg
  refine (is_frameSum x).unique ⟨h.nonneg, fun p => ?_, ?_⟩
  · simpa only [Function.comp_apply, hf.pairing h0] using h.pairing_le (f p)
  · simpa only [Function.comp_apply, hf.pairing h0] using h.eq

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Sonde
open Sight ArithmeticGeometry.Langlands.Adic ArithmeticGeometry.Langlands.Adic EN _root_.Filter Blocks
open scoped _root_.Topology

variable [Env] {p : ℕ} [Fact p.Prime] {B : Blocks p} {t : Run} {J : ℕ} {i : Fin B.r}
variable (S : Sonde B t J i) {u : ℕ → PosReal}

attribute [local instance] CutRepAPI.complete

variable [StationAPI] [PatchTheorem] [CutRepAPI]

@[expose] public def cue (u) (j : B.X) : (S.C.active.win u).Flags :=
  (S.atWidth u).helper (S.helperPatch j.1) (S.highLabel j.1) j.2

namespace Act
variable {S} (A : S.Act u)

variable [Panel.Session.API]

section
variable [Panel.EvalAPI]

private lemma see_high (j) : A.see (S.cue u j) = A.high j := by
  rw [cue, Crew.Station.helper, GradeSeq.Patch.render_eq _ (A.full_H _).full]
  apply (A.lanes_H _).show_roll (A.full_H _) (A.calm_H j)
    ((S.atWidth u).helperPath_internal ..)
    (c := fun n a t => ((S.cab n).screen.lineFlag .pos
      (S.C.zH j.2 n (S.highLabel j.1 n a)).piece (u n)).ge t)
  · intro e
    exact (((S.atWidth u).traces_H j.2 (fun n => S.highLabel j.1 n (e n))).rep .pos).cuts
  · exact fun _ => .of_forall fun _ a => ⟨.pos, _, _, (S.C.pos_H j.2 _ _).symm, rfl⟩

private lemma see_sum :
    A.see (frameSum (S.cue u)) = frameSum A.high := by
  calc
    _ = frameSum (A.see ∘ S.cue u) := send_frame A.views.isometry A.views.zero _
    _ = _ := congrArg frameSum (funext A.see_high)

end

variable [UltraResults] [SortTheorem] [Panel.BookAPI]

private abbrev D (S : Sonde B t J i) (u) := (S.atWidth u).desk

private lemma see_seal {z : S.C.Strip} {f} (hf : (S.atWidth u).Seal z f)
    (l a) {x} (hx : A.P.Mild x) (h : ∀ n, (z n).piece.pagePoint a = x n) :
    A.see (((D S u).read l).pt a f) = A.P.book x := by
  let e := Classical.ofNonempty (α := S.C.batch.Path)
  rw [hf.point l a e]
  apply A.views.show_plain hx ((hf e).rep a).cuts
  exact fun _ => .of_forall fun n => ⟨_,_,_,(h n).symm,rfl⟩

private lemma see_F (l) :
    A.see (((D S u).read l).pos (D S u).fullX) = A.F :=
  A.see_seal (S.atWidth u).seal_F l .pos A.mild_F S.C.pos_F

private lemma see_N (l) :
    A.see (((D S u).read l).neg (D S u).fullX) = A.N :=
  A.see_seal (S.atWidth u).seal_F l .neg A.mild_N S.C.neg_F

private lemma see_B (l) :
    A.see (((D S u).read l).pos (D S u).xCut) = A.base :=
  A.see_seal (((S.atWidth u).seal_pref _).place (B.ix J)) l .pos A.mild_B S.C.pos_B

private lemma see_V (l) :
    A.see (((D S u).read l).pos (D S u).yTail) = A.V :=
  A.see_seal (S.atWidth u).seal_yTail l .pos A.mild_V S.C.pos_V

omit [Panel.BookAPI] [Panel.Session.API] [StationAPI] [PatchTheorem] [CutRepAPI]
  [UltraResults] [SortTheorem] in
private lemma see_add (x y) :
    A.see (coneAdd x y) = coneAdd (A.see x) (A.see y) :=
  A.views.isometry.coneAdd A.views.zero ..

omit [Panel.BookAPI] [Panel.Session.API] [StationAPI] [PatchTheorem] [CutRepAPI]
  [UltraResults] [SortTheorem] in
private lemma see_pair (x y) :
    pairing (A.see x) (A.see y) = pairing x y :=
  A.views.isometry.pairing A.views.zero ..

private lemma add_nX (l) :
    coneAdd A.F (A.see ((D S u).nX l)) = A.base := by
  rw [← A.see_F l, ← A.see_B l, ← A.see_add, (S.atWidth u).sound.pos_full_nX]

include A in
public lemma cue_support [Panel.Session.FrameAPI] [Panel.EvalAPI]
    (l) : FrameSupport (S.cue u) ((S.atWidth u).desk.nX l) := by
  intro z
  have h := A.support_high (A.add_nX l) (A.see z)
  simp_rw [← A.see_high, A.see_pair] at h
  exact h

end Act

variable [UltraResults] [SortTheorem] [Panel.Session.Moves]
variable (r : Rules p (AinfC p))

private lemma see_wind (l) {f} (hf : S.broad.desk.Exterior f) :
    S.wind l (S.here.see ((S.broad.desk.read l).pos f)) =
      S.here.see ((S.broad.desk.read l).pos ((1 + S.broad.desk.breeze r i l) * f)) := by
  let e := Classical.ofNonempty (α := S.C.batch.Path)
  obtain ⟨x,hx⟩ := CutRepAPI.surj (S.X.win S.W) (S.broad.book.pt .pos (f.map (S.broad.path e)))
  have h (d : S.C.batch.Path) :
      (S.X.win S.W).Cuts (fun n t => (x n).ge t)
        (S.broad.book.pt .pos (f.map (S.broad.path d))) := by
    rw [S.broad.path_plain_matrix hf.mem d e]
    exact hx.cuts
  change S.wind l (S.here.see ((S.broad.read l).pt .pos _)) =
    S.here.see ((S.broad.read l).pt .pos _)
  rw [S.broad.read_pt, S.broad.read_pt,
    GradeSeq.Patch.render_eq _ (S.broad_full l), GradeSeq.Patch.render_eq _ (S.broad_full l)]
  apply (S.lanes_main l).turn_roll (S.M.full_W _)
    (S.broad.internal .pos hf.idem.vreg)
    (S.broad.internal .pos (hf.blown_idem r i l).vreg)
    (c := fun n _ t => (x n).ge t) h (S.swing l)
  intro d
  exact S.broad.cuts_shear r i l hf d (h d)

variable [Panel.Session.API] [Panel.Session.FrameAPI] [Panel.BookAPI] [Panel.EvalAPI]

public lemma wake :
    S.broad.desk.Wake r i (S.cue S.W) (frameSum (S.cue S.W)) := by
  have h := S.recovery (S.here.add_nX Classical.ofNonempty)
    (by rw [S.here.see_pair, S.broad.sound.nX_self])
  constructor
  · exact is_frameSum (S.cue S.W)
  · intro l j f hf
    exact ⟨S.broad.spectator _ _ _ l .pos hf, S.broad.spectator _ _ _ l .neg hf⟩
  · rw [← S.here.see_pair, S.here.see_sum]
    exact h.symm.energy
  · intro l
    suffices ∀ x y : (S.C.active.win S.W).Flags, S.here.see x = S.here.see y → x = y by
      apply this
      rw [S.here.see_add, S.here.see_add, S.here.see_sum, S.here.see_F, S.here.see_N,
        h.symm.add, h.add]
    exact fun _ _ hxy => S.here.views.isometry.injective hxy
  · intro l
    rw [← S.here.see_pair, S.here.see_add, S.here.see_sum, S.here.see_N, h.symm.add,
      ← S.see_wind r l S.broad.sound.exterior_yTail, S.here.see_V]
    exact S.front l
  · intro l f g hf hg
    have hr := S.rigid l
    rw [← S.here.see_pair, ← S.here.see_pair (coneAdd _ ((S.broad.desk.read l).pos f)),
      S.here.see_add, S.here.see_add, S.here.see_sum]
    rw [← S.see_wind r l hf, ← S.see_wind r l hg]
    conv_lhs => rw [← S.shelter h.add l, ← hr.add]
    rw [hr.pair]

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Sonde
