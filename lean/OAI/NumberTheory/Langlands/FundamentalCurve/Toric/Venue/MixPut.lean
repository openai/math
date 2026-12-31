module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Venue.MixOut
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.LiftAt.PrismCylinder
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Credit
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSRank
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSMetric
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSMove
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSIndep
import OAI.NumberTheory.Langlands.IndepPair.ScoreTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompatibleOf
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.TwistSlope

/-!
# The mixer
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} {ι : Type} [Fintype ι] {p : ι → R.Place}

namespace Venue
variable (v : Venue p)
variable [Full R]
variable [∀ q : R.Place, q.canSpec.Good]

def pane {X : Reg R} (F : ι → BS X) (p : ι → R.Place) (i : ι) : (p i).Lat X.b :=
  liftAt (p i) X.b (F i).s

/-- Our mixer: local prisms, paste, output HN flag. -/
def mix : Mixer p where
  put F := v.out _ (pane F p)

variable {A X : Reg R} (F : ι → BS X)

lemma mean :
    (v.mix.put F).mean = ∑ i, (p i).weight * (F i).mean := by
  change (v.out _ _).mean = _
  rw [out_mean, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [pane, LiftAt.rank _ (F i).bd, BS.mean, Score.nmean,
    show Ranked.rk (⊤ : X.Cut) = X.b.rank from Sb.rk_top _, mul_div_assoc]

lemma credit (hb : ∀ i, (F i).s.InRange (-1) 1) (t) :
    Credit X.b (t-1) ((v.mix.put F).s.ge t) := by
  have k := Credit.of_hn (v.upper (x := pane F p) 1 (fun i => (LiftAt.bounds _ (hb i)).2)) t
  rw [Mor.aid_push, v.fare_deg] at k
  exact k

private lemma natural (G : ι → BS A) {f : Mor X.b.gen A.b.gen} (hf : X.b.Integral A.b f)
    (h : ∀ i t, f.push ((F i).s.ge t) ≤ (G i).s.ge t) (t) :
    f.push ((v.mix.put F).s.ge t) ≤ (v.mix.put G).s.ge t := by
  have k : (paste p _ (pane F p)).Integral (paste p _ (pane G p)) f :=
    v.integral hf fun i => LiftAt.natural _ (F i).bd (G i).bd hf (h i)
  exact Bundle.Integral.hn k t

lemma mono (G : ι → BS X) (h : ∀ i, (F i).s ≤ (G i).s) :
    (v.mix.put F).s ≤ (v.mix.put G).s := by
  intro t
  simpa only [Mor.aid_push] using v.natural F G X.b.integral_aid
    (fun i a => by rw [Mor.aid_push]; exact h i a) t

lemma mv (e : Link X A) :
    v.mix.put (fun i => (F i).mv e) = (v.mix.put F).mv e := by
  symm
  apply eq_of_le_of_rk_ge
  · exact v.natural F _ e.fits.hom (fun i t => le_refl _)
  · change (v.mix.put _).mean ≤ ((v.mix.put F).mv e).mean
    simp only [v.mean, BS.mean_mv]; exact le_rfl

private lemma put_zero (X : Reg R) :
    v.mix.put (fun _ => (0 : BS X)) = 0 := by
  apply eq_of_le_of_rk_ge
  · intro t
    have h := (v.upper (x := pane (fun _ => (0 : BS X)) p) 0
      (fun i => (LiftAt.bounds _ (show (0 : BS X).s.InRange 0 0 from ⟨le_rfl,le_rfl⟩)).2)).hn t
    rw [Mor.aid_push, Bundle.hn_eq_zero.mpr X.neutral, v.fare_deg, sub_zero] at h
    exact h
  · change BS.mean 0 ≤ (v.mix.put _).mean
    simp [v.mean]

variable (Q : BS A)

omit [∀ q : R.Place, q.canSpec.Good] in
private lemma clear_image {x : A.Cut} (h : A.b.Clear x) :
    ∃ (D : R.Bundle) (f : Mor D.gen A.b.gen),
      D.hn = Score.constant 0 ∧ D.Integral A.b f ∧ f.range = x := by
  let D := Bundle.of (A.b.sat x).obj
  refine ⟨D,D.map A.b (A.b.sat x).incl, Bundle.hn_eq_zero.mpr ?_, ⟨_,rfl⟩,?_⟩
  · exact Bundle.neutral_iff.mpr (h.sat_neutral A.neutral)
  · rw [← Bundle.fiber_range, Sb.range_incl, h.asRat.fiber_sat]

private lemma local_cyl (q : R.Place) (G : BS X)
    {D : R.Bundle} {f : Mor D.gen A.b.gen} (hf : D.Integral A.b f)
    (s : ℝ) (hx : f.range = Q.s.ge s) :
    ((0 : q.Lat D).tensor (liftAt q _ G.s)).form.Integral
      ((liftAt q _ (Q ⊗ₛ G).s).form.shift q (-s)) (f ⊗ₐ aid _) := by
  rw [← LiftAt.cylinder q D _ G.bd, ← Place.Lat.form_shift,
    ← LiftAt.addConst _ (Q ⊗ₛ G).bd]
  apply LiftAt.natural q (G.bd.mapScore _) ((Q ⊗ₛ G).bd.addConst _)
    (hf.tensor X.b.integral_aid)
  intro t
  rw [Score.ge_addConst, show t - -s = s + t by ring]
  change (f ⊗ₐ aid _).push ((tLeft _).sub (G.s.ge t)) ≤ _
  rw [← Sb.top_tensor, Sb.push_tensor, Mor.push_top, hx, Mor.aid_push, ← Sb.rect_eq_tensor]
  exact IndepPair.rect_le_ge_tensor ..

theorem tensor (h : Q.Free) :
    v.mix.put (fun i => Q ⊗ₛ F i) = Q ⊗ₛ v.mix.put F := by
  symm
  apply eq_of_le_of_rk_ge
  · apply (IndepPair.tensor_le_iff ..).mpr
    intro s t
    obtain ⟨D,f,hd,hf,hx⟩ := clear_image (h s)
    have k := (v.focus (pane F p) (pane (fun i => Q ⊗ₛ F i) p)
      hd hf (-s) (fun i => local_cyl Q _ (F i) hf s hx) t).1
    rw [hx, show t+0- -s = s+t by ring] at k
    rw [Sb.rect_eq_tensor]; exact k
  · change (v.mix.put _).mean ≤ (Q ⊗ₛ _).mean
    simp only [v.mean, BS.mean_tensor, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      v.mass, one_mul]
    exact le_rfl

theorem fixed (h : Q.Free) : v.mix.put (fun _ => Q) = Q := by
  have g := v.mv (fun _ => Q ⊗ₛ (0 : BS 1)) (Link.unitR _)
  rw [v.tensor (fun _ => (0 : BS 1)) Q h, v.put_zero] at g
  simpa only [BS.mv_unitR] using g

end Venue
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
