module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Scan
public import OAI.NumberTheory.Langlands.Biscore.BiscorePush
import OAI.NumberTheory.Langlands.Biscore.BiscoreGrid
import OAI.NumberTheory.Langlands.FlagOps

/-!
# Pure row identity and invariance under small shears
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

open Tray

variable {I : Type} {U : UFrame I} {R ι : Type} [CommRing R] [Finite R] [Fintype ι] [DecidableEq ι]
  {j : ι} {b : Rig U R ι}

namespace Bank

lemma twist (b : Bank R ι) (v : ι → b.g.S) (hv : v j = 1)
    (w : ι → R) (e : ∀ k, b.g.red (v k) = w k) :
    b.bath + b.T.tag ((b.g.coord j).trans (b.g.substitution (slide j v hv)).port) 1 =
    b.bath + b.T.tag (b.g.badge (port (Submodule.span R {w}))) 1 := by
  have h := (b.T.walk_coord b.g j).run ((b.g.substitution (slide j v hv)).port)
  rw [Rack.run_add, Thermal.substitution_bath, Thermal.run_tag] at h
  refine h.eq_of (b.T.walk_badge ..) ?_
  intro i x y
  change ((b.g.strips ι).Agree i (slide j v hv x) (slide j v hv y) ∧
    b.g.enc (slide j v hv x j) _ = b.g.enc (slide j v hv y j) _) ↔ _
  rw [slide_self, slide_self, b.g.agree_auto]
  apply and_congr_right
  intro ha
  rw [← sub_eq_zero, b.g.linear x y v i ((b.g.agree_strips ..).mp ha), funext e]
  change w ⬝ᵥ (b.g.chip x i - b.g.chip y i) = 0 ↔
    read (Submodule.span R {w}) (b.g.chip x i) = read (Submodule.span R {w}) (b.g.chip y i)
  rw [dotProduct_sub, sub_eq_zero, read_span]

end Bank

namespace Rig.Line

variable (v : b.Line j)

omit [Finite R] in
lemma pure :
    (v.pick 0).tag 1 =
    b.marker (fun i => (b i).T.tag
      (((b i).g.coord j).trans ((b i).g.substitution (v.shear i)).port) 1) := by
  rw [← b.tag_front]
  apply Pick.hot
  intro i s x y
  rw [same]
  change _ ↔ v.shear i x.2 j = v.shear i y.2 j
  simp only [Pi.zero_apply, add_zero, self]

omit [Finite R] in
lemma pure_hot : (v.pick 0).tag 1 = ((b.coord j).move v.shear).tag 1 := by
  rw [hot_shear, Pick.tag_move, tag_single_clean, Pick.tag_move]

omit [Finite R] in
lemma pure_cold : (v.pick 0).tag (-1) = ((b.coord j).move v.shear).tag (-1) := by
  rw [cold_shear, Pick.tag_move, tag_single_clean, Pick.tag_move]

end Rig.Line

namespace Rig

variable (b)
local notation "other" j:max => ({j} : Set ι)ᶜ

omit [Finite R] in
lemma apart_other (j : ι) : (b.coord j).Apart (b.axes (other j)) := by
  intro i _
  simp only [coord, axes, front, DigitPack.coord_eq, DigitPack.axes]
  apply Port.Apart.post
  obtain ⟨p,e⟩ := Port.inside_coord (a:=fun _ => (b i).g.Solo) (Set.mem_singleton j)
  rw [e]
  exact (Port.apart_slots _ disjoint_compl_right).pre_left _

omit [Finite R] in
lemma same_other (j : ι) (i s x y) :
    (b.apart_other j).sum.Same i s x y ↔ x.2 = y.2 := by
  rw [Pick.Apart.same]
  change x.2 j = y.2 j ∧
    ((b i).g.axes (other j)).get x.2 = ((b i).g.axes (other j)).get y.2 ↔ _
  refine ⟨fun ⟨e,g⟩ => ?_, fun h => by rw [h]; trivial⟩
  funext k
  by_cases h : k = j
  · exact h ▸ e
  simpa only [DigitPack.axes, Port.get_slots] using congrFun g ⟨k,h⟩

omit [Finite R] in
lemma orbit_other (j : ι) (i s x y) :
    (b.apart_other j).sum.Orbit i s x y ↔ x.1 = y.1 := by
  constructor
  · intro e
    have t := congrArg Prod.fst e
    exact t
  intro e
  refine Prod.ext e ((b.same_other j i s _ _).mp ?_)
  exact Port.get_put ..

end Rig

private lemma cancel_push {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (f : RankHom L L) {p q : Biscore L} (c : p.Comm q)
    (e : p.push f = p) (h : c.add.push f = c.add) : q.push f = q := by
  have d : p.Comm (q.push f) := e ▸ c.push f
  refine Biscore.ext (d.1.cancel c.1 ?_) (d.2.flip.cancel c.2.flip ?_)
  · have z := congrArg Biscore.pos h
    rw [Biscore.push_pos, Biscore.Comm.pos_add, f.mapScore_add, ← p.push_pos, e] at z
    exact z
  · have z := congrArg Biscore.neg h
    rw [Biscore.push_neg, Biscore.Comm.neg_add, f.mapScore_add, ← p.push_neg, e] at z
    exact z

namespace Voice.Tuned

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {V : Voice b L}
variable [Nontrivial R] {r : ℝ} (h : V.Tuned r) (v : b.Line j)
include h

/-- Pure unit row velocity is the marker measurement of the reduced row. -/
lemma pure {w} (e : v.Lifts w) :
    V.read (v.pick 0) 1 = V.read (b.panel (Submodule.span R {w})) 1 := by
  have a := (h.clean v).hot.gauss
  have c := (h.panel (Submodule.span R {w})).hot.gauss
  unfold read
  rw [v.pure] at a ⊢
  simp only [Rig.panel, Rig.deck, b.tag_front] at c ⊢
  refine congrArg Score2.toScore (h.twins a c 1 zero_lt_one (.of_forall fun i => ?_))
  have scale (x : (b i).S.Flag (b i).Mkr) : x.scale 1 = x :=
    Score2.ext (congrArg Score.ge (Score.scale_one x.toScore))
  rw [scale, scale]
  exact (b i).twist _ _ w (e i)

lemma fix_coord (e : v.Lifts (Pi.single j 1)) :
    (h.coord j).key.push (V.act v.shear) = (h.coord j).key := by
  have g : (b.single j).Lifts (Pi.single j 1) := by
    intro i k
    by_cases z : k = j <;> simp [Rig.single, z]
  apply Biscore.ext
  · rw [Biscore.push_pos, Sworn.pos, (h.coord j).act]
    have z := (h.pure v e).trans (h.pure _ g).symm
    simpa only [read, v.pure_hot, Rig.Line.tag_single_clean] using z
  · rw [Biscore.push_neg, Sworn.neg, (h.coord j).act]
    unfold read
    rw [← v.pure_cold, v.cold]

lemma fix_other (e : v.Lifts (Pi.single j 1)) :
    (h.axes {j}ᶜ).key.push (V.act v.shear) = (h.axes {j}ᶜ).key := by
  have a := b.apart_other j
  have p := h.coord j
  have q := h.axes {j}ᶜ
  apply cancel_push _ (p.comm q a) (h.fix_coord v e)
  apply Biscore.ext
  · rw [Biscore.push_pos, Biscore.Comm.pos_add, Sworn.pos, Sworn.pos,
        ← p.read_sum q a, (p.sum q a).act]
    have f : (a.sum.move v.shear).tag 1 = a.sum.tag 1 := by
      apply Rig.Pick.hot
      simp only [Rig.Pick.same_move, b.same_other, EmbeddingLike.apply_eq_iff_eq]
      intros; trivial
    unfold read
    rw [f]
  · rw [Biscore.push_neg, Biscore.Comm.neg_add, Sworn.neg, Sworn.neg,
        ← p.read_sum q a, (p.sum q a).act]
    have f : (a.sum.move v.shear).tag (-1) = a.sum.tag (-1) := by
      apply Rig.Pick.cold
      simp only [Rig.Pick.orbit_move, b.orbit_other]
      intros; trivial
    unfold read
    rw [f]

end Voice.Tuned

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
