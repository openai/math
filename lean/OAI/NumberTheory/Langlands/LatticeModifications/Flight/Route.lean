module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Sky
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RasterOps
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.AbelSbBasic
public import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.Cuts.IntegralEuler
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recognize

/-!
# Route: sky lifting via an abstract grid

A screen taken entirely from nonnegative points, with reachability
from the corner (given a bit of room).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight.Route

open Pair _root_.CategoryTheory Filter Topology
open scoped Ac

variable {ι : Type} {C D : TriCat.{0}} {E : Ac.{0}}
    {s : Sky ι D E} {a : ι → ℚ} {v : AF D.ac E}
    {X Y Z : D}

/-- Observations assembled in the region. -/
inductive Taken (s : Sky ι D E) (a : ι → ℚ) : AF D.ac E → Prop where
  | point {x} (ge : a ≤ x) : Taken s a (s.test x)
  | iso {u v} (h : Taken s a u) (e : AI u v) : Taken s a v
  | sum {I : Type} [Finite I] {v : I → AF D.ac E} (h : ∀ i, Taken s a (v i)) :
      Taken s a (sumAF v)

namespace Taken

theorem vanishes (t : Taken s a v) (h : s.Lit a X) (j : ℤ) (hj : j ≠ 0) :
    IsZeroA (obs v X j) := by
  induction t with
  | point ge => exact h ge hj
  | iso _ e ih => exact ih.of_iso (e.app _).symm
  | sum _ ih => exact sumAF.zero_iff.mpr ih

variable [Abel E]

theorem monic (t : Taken s a v) {f : X ⟶ Y}
    (h : ∀ x, a ≤ x → (s.map x f).Monic) :
    (v.map (D.packMor f)).Monic := by
  induction t with
  | point ge => exact h _ ge
  | iso _ e ih =>
    rw [e.inv_conj]
    exact (e.app _).inv_monic.seq (ih.seq (e.app _).hom_monic)
  | sum _ ih => exact (bipro.monic_map_iff _).mpr ih

theorem kernels (t : Taken s a v) {f : X ⟶ Y} {g : X ⟶ Z}
    (h : ∀ x, a ≤ x → (s.map x f).ker ≤ (s.map x g).ker) :
    (v.map (D.packMor f)).ker ≤ (v.map (D.packMor g)).ker := by
  induction t with
  | point ge => exact h _ ge
  | iso _ e ih =>
    rw [e.inv_conj, e.inv_conj]
    simp only [Mor.ker_seq, (e.app _).hom_monic.ker, Mor.pull_bot]
    exact Mor.pull_mono _ ih
  | sum _ ih =>
    simp only [sumAF, bipro.ker_map]
    exact Sb.prodPi_le_prodPi.mpr ih

variable [Measured E]

theorem generates (t : Taken s a v) {B : ℕ → D} {q : ∀ n, B n ⟶ X} (h : s.Generates a q) :
    Draft.Generates v q := by
  induction t with
  | point ge => exact h.generates ge
  | iso _ e ih =>
    refine ih.congr (fun n => ?_)
    rw [e.inv_conj, (len E).rk_epic_seq (e.app _).inv_epic,
      (len E).rk_seq_monic _ (e.app _).hom_monic, (len E).iso (e.app _)]
  | @sum I _ _ _ ih =>
    let := Fintype.ofFinite I
    simpa [Draft.Generates, sumAF, Length.apply_bipro,
      Length.rk_bipro_map, Finset.sum_sub_distrib] using
      (tendsto_finsetSum Finset.univ (fun i _ => ih i))

end Taken

variable {s₀ : Format} {R : Screen s₀ D E}

theorem taken_pos (t : ∀ i, Taken s a (R.view i)) (h : s.Lit a X) :
    R.grid.Pos (D.pack X) :=
  Screen.pos_iff_zero.mpr fun i => (t i).vanishes h

variable [Abel E] [Measured E]

lemma reaches_eq {B : ℕ → D} {q : ∀ n, B n ⟶ X} {p}
    (r : Draft.Reaches q p v)
    {f g : Mor (D.pack X) (D.pack Y)} (h : p.map f = p.map g) :
    v.map f = v.map g := by
  induction r with
  | corner => exact h
  | iso _ e ih => rw [e.inv_conj, e.inv_conj g, ih]
  | sum _ ih => exact congrArg bipro.map (funext ih)
  | lace _ b _ _ _ epi _ _ ih =>
    apply epi.cancel.mp
    rw [← b.natural, ← b.natural g, ih]

structure Landmark (s : Sky ι D E) (R : Screen s₀ D E) (a : ι → ℚ) : Prop where
  le : a ≤ 0
  taken i : Taken s 0 (R.view i)
  reaches {B : ℕ → D} {T : D} {q : ∀ n, B n ⟶ T} :
    s.Generates a q → ∀ i, Draft.Reaches q (s.test 0) (R.view i)

namespace Landmark

variable (l : Landmark s R a)
include l

lemma pos (h : s.Lit 0 X) : R.grid.Pos (D.pack X) := taken_pos l.taken h

lemma early (h : s.Lit a X) : s.Lit 0 X := fun _ ge => h (l.le.trans ge)

lemma spread (hx : s.Lit a X) (f g : X ⟶ Y) (e : s.map 0 f = s.map 0 g) (i) :
    (R.view i).onTri f = (R.view i).onTri g := by
  have gen : s.Generates a (fun _ => 𝟙 X) := ⟨fun _ => hx,hx,fun _ _ => by
    change Tendsto (fun _ => _ - (len E).rk ((s.test _).map (aid (D.pack X)))) _ _
    simp⟩
  exact reaches_eq (l.reaches gen i) e

variable {Q : Price D}

lemma faithful (proj : R.Projects Q) (hx : s.Lit a X) (hy : s.Lit 0 Y)
    (f g : X ⟶ Y) (e : s.map 0 f = s.map 0 g) : f = g :=
  proj.good.hom_ext (l.pos (l.early hx)) (l.pos hy) (l.spread hx f g e)

lemma calm (proj : R.Projects Q) (hx : s.Lit 0 X) (hy : s.Lit 0 Y)
    (k : ℤ) (hk : k < 0) (f : X ⟶ D.shift Y k) : f = 0 := by
  have b : (k:ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
  exact Q.orth (proj.phases (l.pos hx)).1
    (Q.low_mono ((Q.low_shift_int k).mpr (proj.phases (l.pos hy)).2) (by linarith)) f

end Landmark

def Enhanced (C : TriCat.{0}) : Prop :=
  ∃ D : DG.DGCat.{0}, ∃ _ : DG.Stable D, D.triCat = C

structure Chart (s : Sky ι D E) (F : C ⥤ D) (a : ι → ℚ) where
  left : Price C
  right : Price D
  format : Format
  screen : Screen format D E
  enh : Enhanced C
  leftDC : left.DirectComplete
  rightDC : right.DirectComplete
  display : left.Display right F
  projects : screen.Projects right
  mark : Landmark s screen a

namespace Chart

variable {F : C ⥤ D} (c : Chart s F a)

abbrev pre : Screen c.format C E where
  view i := c.display.exact.af.seq (c.screen.view i)
  edge t k := (c.screen.edge t k).pre c.display.exact.af

theorem preproj : c.pre.Projects c.left := by
  obtain ⟨T,h⟩ := c.projects.exists_sound
  let Tp : Projector c.pre := {
    cat := T.cat
    price := T.price
    proj := F ⋙ T.proj
    exact := c.display.exact.comp T.exact
    screen := T.screen
    compare i := (T.compare i).pre c.display.exact.af
    edge _ _ _ := T.edge _ _ _
  }
  refine ⟨c.enh,c.projects.ok,Tp,h.model,
    fun g => h.above (c.display.ge_iff.mpr g),
    fun g => h.below (c.display.low g), ?_, ?_, ?_⟩
  · intro x; rw [← c.display.mass]; exact h.mass _
  · intro x; rw [← c.display.mass]; exact h.mass' _
  · intro i x; rw [← c.display.mass]; exact h.observed i _

variable {U V W : C}

theorem pos (h : s.Lit 0 (F.obj U)) : c.pre.grid.Pos (C.pack U) :=
  Screen.pos_iff_zero.mpr fun i j hj =>
    ((c.mark.taken i).vanishes h j hj).of_iso
      ((c.screen.view i).sampleIso (c.display.exact.shift U j).some)

theorem hom_ext (hu : s.Lit a (F.obj U)) (hv : c.pre.grid.Pos (C.pack V))
    (f g : U ⟶ V) (e : s.map 0 (F.map f) = s.map 0 (F.map g)) : f = g :=
  c.preproj.good.hom_ext (c.pos (c.mark.early hu)) hv (c.mark.spread hu _ _ e)

include c

theorem factor (f : U ⟶ W) (i : V ⟶ W)
    (hu : s.Lit a (F.obj U)) (hv : s.Lit 0 (F.obj V)) (hw : s.Lit 0 (F.obj W))
    (m : ∀ x, 0 ≤ x → (s.map x (F.map i)).Monic)
    (r : (s.map 0 (F.map f)).range ≤ (s.map 0 (F.map i)).range) :
    ∃ g, g ≫ i = f := by
  obtain ⟨M,p,t⟩ := C.cone i
  have mo : c.pre.grid.Mono (C.packMor i) :=
    ⟨c.pos hv, c.pos hw, fun l => (c.mark.taken l).monic m⟩
  refine t.lift (c.hom_ext hu (c.preproj.good.cone t mo) _ _ ?_)
  let v := c.display.exact.af.seq (s.test 0)
  change v.map (C.packMor f ≫ₐ C.packMor p) = v.map 0
  rw [AF.map_seq, AF.map_zero, ← Mor.range_le_ker_iff]
  refine le_trans r ?_
  change (v.map (C.packMor i)).range ≤ _
  rw [Mor.range_le_ker_iff, ← v.map_seq, show C.packMor i ≫ₐ C.packMor p = 0 from t.comp,
    v.map_zero]

variable [LiftAPI] {B : ℕ → C}

theorem oneGrid (q : ∀ n, B n ⟶ U) (g : ∀ n, B n ⟶ V)
    (h : s.Generates 0 (fun n => F.map (q n))) (hv : s.Lit 0 (F.obj V))
    (step : ∀ n, ∃ u, u ≫ q (n+1) = q n ∧ u ≫ g (n+1) = g n)
    (ker : ∀ n x, 0 ≤ x → (s.map x (F.map (q n))).ker ≤ (s.map x (F.map (g n))).ker) :
    ∃! f, ∀ n, q n ≫ f = g n := by
  refine LiftAPI.oneGrid c.leftDC c.preproj ?_ (c.pos hv) _ step
    (fun n l => (c.mark.taken l).kernels (ker n))
  exact {
    target := c.pos h.target
    source n := c.pos (h.source n)
    step n := (step n).imp fun _ => And.left
    generates i := (c.mark.taken i).generates h
  }

theorem lift (q : ∀ n, F.obj (B n) ⟶ X) (h : s.Generates a q)
    (step : ∀ n, ∃ u, F.map u ≫ q (n+1) = q n)
    (rel : ∀ n, s.Relates F (q n) (len E (s.val 0 X))) :
    Draft.Emerges F q := by
  refine LiftAPI.emerges c.leftDC c.rightDC c.display c.projects {
    target := c.mark.pos (c.mark.early h.target)
    source n := c.mark.pos (c.mark.early (h.source n))
    step := step
    reaches := c.mark.reaches h
    relation := ?_
  }
  intro n ε hp
  obtain ⟨Y,r,hy,e,w⟩ := rel n ε hp
  refine ⟨Y,r,c.mark.pos hy,e,?_⟩
  rw [add_comm (len E _)]
  exact w

end Chart

variable {F : C ⥤ D}

def Charts (s : Sky ι D E) (F : C ⥤ D) : Prop :=
  ∀ a, Sky.Left a → Nonempty (Chart s F a)

lemma Charts.any (w : Charts s F) : ∃ a, Nonempty (Chart s F a) :=
  ⟨_,w (fun _ => -1) fun _ => neg_lt_zero.mpr zero_lt_one⟩

theorem Charts.calm (w : Charts s F)
    (hx : s.Lit 0 X) (hy : s.Lit 0 Y)
    (k : ℤ) (hk : k < 0) (f : X ⟶ D.shift Y k) : f = 0 :=
  let ⟨_,⟨c⟩⟩ := w.any
  c.mark.calm c.projects hx hy k hk f

theorem Charts.path [LiftAPI] (w : Charts s F)
    (co : ∀ x, (s.test x).Cohom) : s.Path F where
  exact := let ⟨_,⟨c⟩⟩ := w.any; c.display.exact
  cohom := co
  faithful hu hv :=
    let ⟨_,ha,h⟩ := hu
    let ⟨c⟩ := w _ ha
    c.hom_ext h (c.pos hv)
  faithfulTop hu hv :=
    let ⟨_,ha,h⟩ := hu
    let ⟨c⟩ := w _ ha
    c.mark.faithful c.projects h hv
  factor f i hu :=
    let ⟨_,ha,h⟩ := hu
    let ⟨c⟩ := w _ ha
    c.factor f i h
  oneGrid q g := let ⟨_,⟨c⟩⟩ := w.any; c.oneGrid q g
  lift q _ ha := let ⟨c⟩ := w _ ha; c.lift q

end OAI.NumberTheory.Langlands.LatticeModifications.Flight.Route
