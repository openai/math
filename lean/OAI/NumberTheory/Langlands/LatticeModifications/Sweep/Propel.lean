module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Force
public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Dock
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Budget
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Attune
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Crank
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Propagating through the joint motor
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe

variable [PricingAPI]

private lemma under_dock [ComparisonAPI]
    {d : ℕ} {z : ℍ} {C : DGCat.{0}} [Stable C] {P : Price C.triCat}
    {u : Dock P} (hu : u.Fits)
    {W : DGCat.{0}} [Stable W] {R : Drum W}
    {f : C ⟶ W} (hf : P.Display R.P f.h)
    {B K : (axle d C).Obj} {p e h : ℝ}
    (prep : Prepare (R.sound d z) ((pipe d f).obj B) ((pipe d f).obj K) p e h) :
    Prepare (u.q.sound d z) ((pipe d u.i).obj B) ((pipe d u.i).obj K) p e h := by
  obtain ⟨a,valid,g,sq,disp⟩ := hu.display hf
  have q := (Prepare.display (display_pipe (R := R) (S := a.q) (valid.disp R.full) d z)).mpr prep
  apply (Prepare.display (display_pipe (R := u.q) (S := a.q) disp d z)).mp
  have q' := q.iso (objPipeComp d f a.i B).symm (objPipeComp d f a.i K).symm
  rw [← sq] at q'
  exact q'.iso (objPipeComp ..) (objPipeComp ..)

private def afterTap {d : ℕ} {C E W W' : DGCat.{0}}
    {i : C ⟶ E} {G : C ⟶ W} {g : E ⟶ W'} {j : W ⟶ W'}
    (sq : i ≫ g = G ≫ j)
    (x : ℚ) (A : (axle d C).Obj) :

    (tap d W' x).obj ((pipe d g).obj ((pipe d i).obj A)) ≅
      j.obj (G.obj ((tap d C x).obj A)) := by
  refine (tap d W' x).mapIso (objPipeComp d i g A).symm ≪≫ objPipeTap d (i ≫ g) x A ≪≫ ?_
  rw [sq]
  exact DMap.objComp ..

variable {d : ℕ} {b : Book}

private lemma rec_drum
    {C : DGCat.{0}} [Stable C] (R : Drum C) (book : b.Ready d)
    (A : (axle d C).Obj) {a : ℝ} (ha : 0 ≤ a)
    (low : ∀ x : ℚ, |(x:ℝ)| ≤ 1 → R.P.mass ((tap d C x).obj A) ≤ a) :
    (R.sound d I).mass A ≤ b.rates.recover I 0 1 1 * a := by
  apply recover_mass (book R).budget.toBoxes I zero_lt_one zero_lt_one ha
  intro x hx
  rw [sub_zero] at hx
  exact low x hx.le

variable [ComparisonAPI]

private lemma pushed {C W : DGCat.{0}} [Stable C] [Stable W]
    {P : Price C.triCat} {u : Dock P} (hu : u.Fits)
    (book : b.Ready d)
    {Q : Price W.triCat} {G : C ⟶ W} {η : ℝ} (hn : 0 ≤ η)
    (spin : Spin P Q G.h 3 η)
    {A B K : (axle d C).Obj}
    (ext : (axle d C).triCat.ext A B K)
    {p e h : ℝ}
    (prep : Prepare (u.q.sound d I) ((pipe d u.i).obj B) ((pipe d u.i).obj K) p e h)
    {a : ℝ} (ha : 0 ≤ a)

    (cheap : ∀ x : ℚ, |(x:ℝ)| ≤ 1 → Q.mass (G.obj ((tap d C x).obj A)) ≤ a)
    (t : ℚ) :
    Q.mass (G.obj ((tap d C t).obj B)) ≤
      b.rates.eval I |(t:ℝ)| * (128 * (b.spinLight d I * η * h) +
        16384 * (b.rates.recover I 0 1 1 * a + b.spinHeavy I * 3 * e)) := by
  obtain ⟨v,vv,g,sq,s⟩ := hu.spin spin
  have read (x : ℚ) (U : (axle d C).Obj) :
      v.q.P.mass ((tap d v.E x).obj ((pipe d g).obj ((pipe d u.i).obj U))) =
        Q.mass (G.obj ((tap d C x).obj U)) :=
    (v.q.P.mass_iso (afterTap sq x U)).trans (vv.mass _)
  have born := rec_drum v.q book ((pipe d g).obj ((pipe d u.i).obj A)) ha
    (fun x hx => (read x A).le.trans (cheap x hx))
  have powered := prep.motor (ext.map (pipe d u.i).exact)
    (Spin.crank (R := u.q) (S := v.q) s book (by norm_num) hn I)
    (mul_nonneg (b.spinHeavy_pos _).le (by norm_num))
    (mul_nonneg (b.spinLight_nonneg ..) hn)
  rw [← read]
  refine ((book v.q).budget.eval I (t := t) le_rfl _).trans
    (mul_le_mul_of_nonneg_left (powered.trans ?_) (b.rates.eval_pos ..).le)
  gcongr

omit [PricingAPI] [ComparisonAPI] in
private lemma sum_fee {L J M e a c : ℝ} (hl : 0 ≤ L) (hj : 0 ≤ J) (hm : 0 ≤ M)
    (he : 0 ≤ e) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    L*c + (J*a + M*e) ≤ (L+J+M)*(e+c+a) := by
  rw [add_mul, add_mul, add_assoc]
  gcongr 3 <;> linarith

theorem forceAPI [FundingAPI] [Docks] : ForceAPI := by
  constructor
  intro d w t
  obtain ⟨b,book⟩ := book_exists d
  let L := 128 * b.spinLight d I * b.turn w d t
  let J := 16384 * b.rates.recover I 0 1 1
  let M := 16384 * b.spinHeavy I * 3 * b.turn w d t
  have ev := b.rates.eval_pos I |(t:ℝ)|
  have turn := b.turn_pos w d t
  have l : 0 ≤ L := by unfold L; have := b.spinLight_nonneg d I; positivity
  have j : 0 < J := mul_pos (by norm_num) (b.rates.recover_pos ..)
  have m : 0 < M := by unfold M; have := b.spinHeavy_pos I; positivity
  refine ⟨b.rates.eval I |(t:ℝ)| * (L+J+M), by positivity, ?_⟩
  intro X s y A B β p f e h g η a sound hs hn fits cheap
  obtain ⟨K,φ,tri⟩ := (axle d X.C).triCat.cone β
  obtain ⟨u,valid⟩ := Docks.build (X.price (w.spot d t))

  have prep := under_dock (R := s.base.loop d (w.spot d t))
    valid (sound _) (hs.prepare book tri)
  have spin : Spin (X.price (w.spot d t)) g.Q g.G.h 3 η :=
    ⟨g.G.exact, fits.lower, fits.upper, fits.mass, fits.charge⟩
  have ha := (g.Q.mass_nonneg _).trans (cheap 0 (by norm_num))
  have he := (miss_nonneg_any ..).trans hs.start
  have hh := ((s.base.sound d I).mass_nonneg _).trans
    (hs.mass t (by simpa using mul_nonneg (show (0:ℝ) ≤ 7 by norm_num) w.pos.le))
  refine (pushed valid book hn spin tri.ext prep ha cheap t).trans ?_
  rw [mul_assoc _ (L + J + M)]
  apply mul_le_mul_of_nonneg_left _ ev.le
  refine (le_of_eq ?_).trans (sum_fee l j.le m.le he ha (mul_nonneg hn hh))
  unfold L J M
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
