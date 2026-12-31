module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Drum.Jet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Graph
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Evaluation and graph test

If L and W are bundles, a rational arrow e : L → W is witnessed by integral
comparisons into a common target X with i : L → X and generically-invertible j :
W → X. Since the jet functor is exact with rank-scaled length, j induces an iso
there. Thus the comparison gives an evaluation from sections of L into the jet
of W. It satisfies the test for all integral comparisons: this follows by taking
the jet of the saturation of the graph (`graph_test` for comparisons with monic
j; `graph_match` in general).

Compatibility with each integral arrow L → L' (`Evaluation.natural`): if it
compares generically to a rational arrow g : W → W', then evaluations on
corresponding sections land in the jet of the saturation of the graph of g.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Drum

open ArithmeticIntersections Arith
open scoped Ac ENNReal

variable {R : Arith} {V : Ac} [Abel V] (D : Drum R.C V)
variable {L W X : R.Bundle} {e : Mor L.gen W.gen}

theorem comparison (h : L.Rat W e) :
    ∃ X : R.Bundle, ∃ i j, L.map X i = e ≫ₐ W.map X j ∧ j.Monic ∧ X.rank = W.rank := by
  let p := bip.desc e (-aid _)
  have hp : p.Epic := by
    intro y
    exact ⟨bip.pair 0 (-y), by simp [p]⟩
  have hk : e.graph = p.ker := by
    apply Sb.ext; intro; simp [p, ← sub_eq_add_neg, sub_eq_zero]
  change (L.bip W).Rational e.graph at h
  let X := (L.bip W).quotient _ h.isSat.2 p hp (h.fiber_sat.trans hk)
  let f := ((L.bip W).sat e.graph).proj
  have hf : (L.bip W).map X f = p := Bundle.quotient_map ..
  have hi : L.map X (bip.inl ≫ₐ f) = e := by
    rw [L.map_seq (L.bip W), L.map_inl, hf]
    exact bip.inl_desc ..
  have hj : W.map X (-(bip.inr ≫ₐ f)) = aid W.gen := by
    rw [W.map_neg, W.map_seq (L.bip W), Bundle.map_inr, hf]
    exact (congrArg Neg.neg (bip.inr_desc ..)).trans (neg_neg _)
  refine ⟨X,bip.inl ≫ₐ f,_,?_,(W.monic_map_iff X (-(bip.inr ≫ₐ f))).mp ?_,rfl⟩
  · rw [hj]; exact hi.trans (Mor.seq_aid _).symm
  · rw [hj]; exact (Mor.IsIso.aid _).monic

variable {P : V}

/-- Pairing into the relevant jet ambient. -/
def pair {A B} (u : Mor P (D.high A)) (v : Mor P (D.high B)) :
    Mor P (D.high (bip A B)) :=
  u ≫ₐ D.high.map bip.inl + v ≫ₐ D.high.map bip.inr

variable {ℓ : Length V ℝ≥0∞} {m : ℝ}

namespace Law
variable {D} (d : D.Law ℓ m) {u : Mor P (D.high L.obj)} {v : Mor P (D.high W.obj)}
  {i : Mor L.obj X.obj} {j : Mor W.obj X.obj}
include d

theorem test :
    ((D.pair u v).range : Sb (D.high (L.bip W).obj)) ≤
        D.jet (L.bip W) (bip.desc (L.map X i) (-(W.map X j))).ker ↔
      u ≫ₐ D.high.map i = v ≫ₐ D.high.map j := by
  let p := bip.desc i (-j)
  have r : D.pair u v ≫ₐ D.high.map p =
      u ≫ₐ D.high.map i - v ≫ₐ D.high.map j := by
    simp [Mor.add_seq, Mor.seq_neg, pair, ← D.high.map_seq, p, sub_eq_add_neg]
  rw [← W.map_neg, ← L.map_desc, jet, Bundle.sat_ker, d.exact.sub_ker]
  erw [Mor.range_le_ker_iff, r, sub_eq_zero]

theorem graph_test (eq : L.map X i = e ≫ₐ W.map X j) (mono : j.Monic) :
    ((D.pair u v).range : Sb (D.high (L.bip W).obj)) ≤ D.jet (L.bip W) e.graph ↔
      u ≫ₐ D.high.map i = v ≫ₐ D.high.map j := by
  have eg : e.graph = (bip.desc (L.map X i) (-(W.map X j))).ker := by
    rw [eq]; apply Sb.ext; intro; simp [← sub_eq_add_neg, sub_eq_zero]
    exact ((W.monic_map_iff X j).mpr mono).eq_iff.symm
  rw [eg]; exact d.test

theorem graph_match (h : L.Rat W e) (eq : L.map X i = e ≫ₐ W.map X j)
    (r : ((D.pair u v).range : Sb (D.high (L.bip W).obj)) ≤ D.jet (L.bip W) e.graph) :
    u ≫ₐ D.high.map i = v ≫ₐ D.high.map j := by
  apply (d.test (L := L) (W := W) (X := X)).mp
  refine r.trans (AF.sub_mono _ ((Bundle.Rational.sat_le_sat h ?_).mpr ?_))
  · rw [← W.map_neg, ← L.map_desc]
    exact Bundle.rational_ker ..
  · rw [eq]
    intro x hx
    rw [Mor.mem_graph] at hx
    simp [hx]

end Law

variable {D}

theorem Evaluation.natural (d : D.Law ℓ m)
    {a} (u : D.Evaluation L W e a)
    {L' W' : R.Bundle} {e' a'} (v : D.Evaluation L' W' e' a') (r : L'.Rat W' e')
    (f : Mor L.obj L'.obj) {g} (s : W.Rat W' g)
    (sq : e ≫ₐ g = L.map L' f ≫ₐ e') :
    ((D.pair a (D.mid.map f ≫ₐ a')).range : Sb (D.high (W.bip W').obj)) ≤
      D.jet (W.bip W') g.graph := by
  obtain ⟨Y,i,j,p,m,_⟩ := comparison s
  obtain ⟨Z,k,t,q,h,_⟩ := comparison (r.seq (W'.rat_map Y j))
  have a1 : W.map Z (i ≫ₐ t) = g ≫ₐ W'.map Z (j ≫ₐ t) := by
    rw [W.map_seq Y, W'.map_seq Y, p, Mor.seq_assoc]
  have a2 : L'.map Z k = e' ≫ₐ W'.map Z (j ≫ₐ t) := by
    rw [W'.map_seq Y, q, Mor.seq_assoc]
  have a3 : L.map Z (f ≫ₐ k) = e ≫ₐ W.map Z (i ≫ₐ t) := by
    rw [L.map_seq L', a1, ← Mor.seq_assoc e, sq, a2, Mor.seq_assoc]
  apply (d.graph_test a1 (m.seq h)).mpr
  rw [u Z _ _ a3, Mor.seq_assoc, v Z _ _ a2]
  rw [D.high.map_seq f, ← Mor.seq_assoc, ← D.num.natural, Mor.seq_assoc]

section
variable (hf : ℓ.Faithful) {A B : V} {f : Mor A B}
include hf

theorem epic (h : ℓ.rk f = ℓ B) (fin : ℓ B ≠ ⊤) : f.Epic := by
  have k : f.range.proj = 0 := by
    rw [← hf.rk_eq_zero]
    apply (ENNReal.add_right_inj fin).mp
    rw [add_zero]
    conv => lhs; lhs; rw [← h]
    exact ℓ.rk_add (ExactA.iff_range.mpr f.range.ker_proj.symm)
  rw [Mor.epic_iff_range, ← f.range.ker_proj, k, Mor.ker_zero]

theorem isIso (mono : f.Monic) (h : ℓ A = ℓ B) (fin : ℓ B ≠ ⊤) : f.IsIso :=
  Mor.isIso_iff.mpr ⟨mono, epic hf ((ℓ.rk_monic mono).trans h) fin⟩

end

namespace Law
variable (d : D.Law ℓ m)
include d

theorem jet_inf {p q} (hp : W.Rational p) (hq : W.Rational q) :
    D.jet W (p ⊓ q) = D.jet W p ⊓ D.jet W q := by
  simp only [jet, hp.sat_inf hq, d.exact.sub_inf]

theorem jet_pull {p} (hp : W.Rational p) (B : R.Bundle) (f : Mor B.obj W.obj) :
    D.jet B ((B.map W f).pull p) = (D.high.map f).pull (D.jet W p) := by
  simp only [jet, hp.sat_pull, d.exact.sub_pull]

theorem evaluation (r : L.Rat W e) : ∃ a, D.Evaluation L W e a := by
  obtain ⟨Y,i,j,f,mono,y⟩ := comparison r
  rw [W.rank_eq_rk, Y.rank_eq_rk] at y
  have h := isIso d.faithful (d.exact.map_monic mono)
    (by rw [d.length, d.length, y]) (by rw [d.length]; simp)
  refine ⟨(D.num.app _ ≫ₐ D.high.map i) ≫ₐ h.iso.inv, fun _ _ _ eq => ?_⟩
  refine (d.graph_match r eq ((d.graph_test f mono).mpr ?_)).symm
  erw [Mor.seq_assoc, h.iso.inv_hom, Mor.seq_aid]

theorem eval_ker (r : L.Rat W e) (he : e.Monic)
    {a} (eval : D.Evaluation L W e a) :
    a.ker = (D.num.app L.obj).ker := by
  obtain ⟨Y,i,j,f,mono,_⟩ := comparison r
  rw [← (d.exact.map_monic mono).ker_seq, eval Y _ _ f]
  refine (d.exact.map_monic ?_).ker_seq _
  rw [← L.monic_map_iff Y, f]
  exact he.seq ((W.monic_map_iff Y j).mpr mono)

theorem jet_length {p} (hp : W.Rational p) :
    ℓ.sb (D.jet W p) = ENNReal.ofReal (m * R.rank p.obj) := by
  rw [jet, AF.sub, ← Length.rk, ℓ.rk_monic (d.exact.map_monic (Sb.incl_monic _)),
    d.length]
  erw [← hp.subbundle.rank_eq_rk]
  rfl

end Law

end OAI.NumberTheory.Langlands.HeckeLFunctions.Drum
