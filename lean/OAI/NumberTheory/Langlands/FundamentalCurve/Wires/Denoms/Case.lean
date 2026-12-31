module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.LossDefs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Workshop
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.RawGeometry
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Marginal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.ProfileRules
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.FundamentalCurve.Stability
import OAI.NumberTheory.Langlands.FundamentalCurve.FarScores
import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Incidence
import OAI.NumberTheory.Langlands.FundamentalCurve.Covariant
import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.FarExact
import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Sequence

/-! # Standalone burners (gates without the denominator condition) -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
open Filter Topology Scores Ground
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
  {W : Wires A k}
  (S : W.Denoms) (F U : Pattern G.Z) {X : W.C}

structure Burner (D : G.Z → G.Z → Mor X X) : Prop where
  sel : S.Selected D
  pos : 0 < W.size X
  tests : G.Tests W.score.nu F D
  shield : W.Shield U D

variable {S F U} {D : G.Z → G.Z → Mor X X} (sel : S.Selection)

include sel

theorem Gate.burner [S.Laws] (g : S.Gate F U) : S.Burner F U g.op where
  sel := sel.seq (sel.right g.i_strict) (sel.left g.p_strict)
  pos := g.pos
  tests := g.tests
  shield := Laws.pole g.has

variable [W.Laws]

theorem Burner.amp (b : S.Burner F U D) {Y} (hy : 0 < W.size Y) :
    S.Burner F U (fun x y => D x y ▷ₐ Y) where
  sel := sel.amp b.sel _
  pos := by rw [W.size_tensor]; exact mul_pos b.pos hy
  shield := b.shield.whisker _ hy
  tests x y := by
    refine ⟨fun h => by simp [(b.tests x y).zero h], fun χ => ?_⟩
    rw [nu, (W.whisker Y hy).depth _ (((sel.eligible b.sel).strict x y).rat)]
    exact (b.tests x y).depth χ

theorem Selection.hasClear {f : Mor X X} (hf : W.score.Clear f) :
    S.Selected (fun _ _ => f) := by
  simpa only [W.score.tr_clear _ hf] using sel.left hf.strict

theorem BurnBox.amp [G.Places] {p} {P : G.Z → G.Z → IsoA X X} (b : S.BurnBox F U p P)
    {Y} (hy : 0 < W.size Y) :
    S.BurnBox F U p (fun x y => (IsoA.refl Y).tensor (P x y)) where
  pos := by rw [W.size_tensor]; exact mul_pos hy b.pos
  sel := sel.tensor (sel.hasClear (W.clear_aid _)) b.sel
  away x y χ h := (W.whiskerL _ hy).strictAt (b.away x y χ h)
  pole x y h := (W.whiskerL _ hy).pole (b.pole x y h)
  depth x y χ h k := by
    change _ ≤ W.score.depth _ (Y ◁ₐ (P x y).hom)
    rw [(W.whiskerL _ hy).depth _ (((sel.eligible b.sel).strict x y).rat)]
    exact b.depth _ _ _ h k

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
end

/-! # Division by a box -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
open Filter Topology Scores Ground
open scoped Ac

variable {G : Ground} [G.Places] {A : Arena G} {k : Type} [Field k]
  {W : Wires A k}

namespace BurnBox
variable [W.Laws] {S : W.Denoms} {U F H : Pattern G.Z} {X : W.C} {p : Nat.Primes}
  {P : G.Z → G.Z → IsoA X X} {D : G.Z → G.Z → Mor X X}
  [G.LambdaRules] (b : S.BurnBox H U p P)
  (sel : S.Selection) (hs : S.Selected D) (ht : G.Tests W.score.nu F D)

include b sel hs ht

/-- As in Binary.Eligible's proof of residue compatibility. -/
private theorem ok (henv : U.Envelope F) (x y) :
    W.DivisionOK (D x y) (P x y).hom (D x y ≫ₐ (P x y).inv) := by
  have hD := (sel.eligible hs).strict x y
  have hP := (sel.eligible b.sel).strict x y
  have hi := (W.inverse (P x y)).rat hP.rat
  have hr := W.seq.rat hD.rat hi
  have bd q : W.score.StrictAt q (P x y).inv ∨
      0 < W.score.depth q (D x y ≫ₐ (P x y).inv) := by
    by_cases ho : x / y ∈ U.carrier
    · right
      rw [(ht x y).zero ((U.nonneg _).trans_lt (henv.margin _ ho)),
        Mor.zero_seq, W.score.depth_zero]
      simp
    have h := b.pole x y (U.of_notMem ho)
    by_cases hw : q ∈ Set.range A.inc
    swap; · exact .inl (h.wandering hw)
    obtain ⟨χ, rfl⟩ := hw
    by_cases hm : χ ∈ G.incidence x y U.carrier
    · right
      apply lt_of_lt_of_le _ (W.seq.depth _ hD.rat hi)
      apply lt_of_lt_of_le _ (add_le_add ((ht x y).depth χ) (h.depth χ))
      rw [← sub_eq_add_neg]
      exact EReal.sub_pos.mpr (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr (D_margin henv ho hm))
    · exact .inl ⟨hi, by simpa [D_out hm] using h.depth χ⟩
  refine W.divisionOK hP ⟨hr, ?_⟩ ⟨by simp, .inr ⟨_, hi, (P x y).hom_inv⟩⟩ ?_
  · intro q
    exact (bd q).elim (fun h => ((hD.strictAt q).seq h).ok) le_of_lt
  · intro q hn
    exact ⟨_, (bd q).resolve_right (fun h => hn (W.score.tan_eq_zero hr h)), (P x y).hom_inv⟩

theorem eligible (henv : U.Envelope F) :
    W.score.Eligible (fun x y => D x y ≫ₐ (P x y).inv) :=
  compatible_pair.mp ((compatible_pair.mpr (sel.eligible hs)).division
    (compatible_pair.mpr (sel.eligible b.sel)) (fun _ => b.ok sel hs ht henv _ _))

omit ht [G.LambdaRules] in
theorem fails {V : Pattern G.Z} (pole : W.Shield V D)
    {x y} {χ : G.Pt} (hp : G.place χ = some p) (hu : U (x / y) = 0) (hv : V (x / y) = 0)
    (lt : G.D V x y χ < G.D F x y χ + G.D H x y χ) :
    ¬ G.Tests W.score.nu F (fun x y => D x y ≫ₐ (P x y).inv) := by
  intro t
  obtain ⟨e, he, hb⟩ := pole x y hv
  have rp := ((sel.eligible b.sel).strict x y).rat
  have rd := ((sel.eligible hs).strict x y).rat
  have rf := W.seq.rat rd ((W.inverse (P x y)).rat rp)
  have depthD : (G.D V x y χ : EReal) < W.score.nu χ (D x y) := calc
    _ < (G.D F x y χ : EReal) + (G.D H x y χ : EReal) := by exact_mod_cast lt
    _ ≤ _ := by
      apply (add_le_add ((t x y).depth χ) (b.depth x y χ hp hu)).trans
      simpa using W.seq.depth (A.inc χ) rf rp
  have dn : 0 < W.score.depth (A.inc χ) (aid X) := by
    rw [← e.hom_inv, he]
    apply lt_of_lt_of_le _ (W.seq.depth _ rd hb.rat)
    apply lt_of_lt_of_le _ (add_le_add le_rfl (hb.depth χ))
    rw [← sub_eq_add_neg]
    exact EReal.sub_pos.mpr depthD
  have z := W.score.tan_eq_zero (W.clear_aid X).rat dn
  rw [W.score.tan_clear _ (W.clear_aid X)] at z
  exact b.pos.ne' (W.score.rank_eq_zero.mpr z)

variable [G.OrbitRules] [G.Marginal] [G.Shrinking]

theorem far (hf : F.IsProfile) (γ : Ultrafilter G.Far)
    (hg : Tendsto Far.prime (γ : Filter G.Far) cofinite) (a) :
    (F a : EReal) ≤ farOrder γ W.score.nu (fun x y => D x y ≫ₐ (P x y).inv) a := by
  apply ge_of_tendsto (tendsto_farOrder ..)
  have le : (γ : Filter G.Far) ≤ Far.escape G := map_le_iff_le_comap.mp hg
  filter_upwards [hg.eventually (eventually_cofinite_ne p),
    (eventually_far_exact (isCompact_singleton (x := a)) hf).filter_mono le] with i hi he
  let x := a / i.jump
  have hu := b.away x 1 i.pt (by simpa [i.label])
  rw [i.le_normalized]
  apply le_trans _ (W.seq.depth _ ((sel.eligible hs).strict x 1).rat hu.rat)
  apply le_trans _ (add_le_add ((ht x 1).depth i.pt) hu.ok)
  rw [add_zero, he a rfl, ← ENNReal.ofReal_mul (i.duration_pos a).le, EReal.coe_ennreal_ofReal]
  exact_mod_cast le_max_left ..

theorem loss {V : Pattern G.Z} (u : U.IsProfile) (f : F.IsProfile) (m : U.Margin F)
    (comm : ∀ x y, (P x y).hom ≫ₐ D x y = D x y ≫ₐ (P x y).hom)
    (pole : W.Shield V D)
    {x y} {χ : G.Pt} (hp : G.place χ = some p) (hu : U (x / y) = 0) (hv : V (x / y) = 0)
    (lt : G.D V x y χ < G.D F x y χ + G.D H x y χ) :
    S.Loss := by
  refine ⟨U, F, X, D, _, _, u, f, m, hs, b.sel, ht, (fun x y h => ⟨_, rfl, b.pole x y h⟩),
    ?_, b.eligible sel hs ht ⟨f.cutoff, m⟩,
    b.fails sel hs pole hp hu hv lt, b.far sel hs ht f⟩
  intro x y
  refine ⟨⟨_, rfl⟩, by simp, ?_⟩
  rw [← Mor.seq_assoc, comm]
  simp

end BurnBox
end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
end

/-! # The loss example given many boxes -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
open Filter Topology Scores Ground
open scoped Ac

variable {G : Ground} [G.Places] {A : Arena G} {k : Type} [Field k]
  {W : Wires A k}
  [G.OrbitRules]

private theorem far_neBot : (Far.escape G).NeBot := by
  have hs : Function.Surjective (Far.prime (G := G)) := by
    intro p
    obtain ⟨χ, h⟩ := OrbitRules.surjective (G := G) (some p)
    obtain ⟨z, hz, t⟩ := (OrbitRules.time_finite χ p h (Real.log p.val)).mpr ⟨1, by simp⟩
    exact ⟨⟨p, χ, z, h, t, hz⟩, rfl⟩
  exact NeBot.comap_of_range_mem inferInstance (by rw [hs.range_eq]; exact univ_mem)

variable [G.LambdaRules] [G.Marginal] [G.Shrinking]
  {S : W.Denoms} [S.Workshop] [S.Laws] [W.Laws] (sel : S.Selection)

include sel

private theorem loss_lt (hs : S.ManyBoxes)
    {H U F V : Pattern G.Z}
    (h : H.IsProfile) (u : U.IsProfile) (f : F.IsProfile) (v : V.IsProfile)
    (hu : H.Margin U) (uf : U.Margin F) (fv : F.Margin V)
    (u0 : U ≠ 0) (v0 : V ≠ 0) (lt : V 1 < F 1 + H 1) :
    S.Loss := by
  have := far_neBot (G := G)
  suffices ∀ᶠ _ in Far.escape G, S.Loss by exact this.exists.choose_spec
  have c := isCompact_singleton (x := (1 : G.Z))
  filter_upwards [Far.tendsto_prime.eventually (hs h hu u u0),
    eventually_far_exact c v, eventually_far_exact c f, eventually_far_exact c h,
    Far.eventually_out c U.isCompact, Far.eventually_out c V.isCompact]
    with i β dv df dh ou ov
  obtain ⟨X, P, b⟩ := β
  obtain ⟨g⟩ := Workshop.gate (D := S) f fv v v0
  have a := (g.burner sel).amp sel b.pos
  refine (b.amp sel g.pos).loss sel a.sel a.tests u f uf ?_ a.shield
    (x := 1 / i.jump) (y := 1) i.label
    (U.of_notMem (by rw [div_one]; exact ou _ rfl))
    (V.of_notMem (by rw [div_one]; exact ov _ rfl)) ?_
  · intro x y
    change (_ ◁ₐ (P x y).hom) ≫ₐ _ = _ ≫ₐ (_ ◁ₐ (P x y).hom)
    simp [tMap_seq_tMap]
  · rw [dv _ rfl, df _ rfl, dh _ rfl, ← mul_add, ← ENNReal.ofReal_add (F.nonneg _) (H.nonneg _)]
    exact ENNReal.mul_lt_mul_right ((ENNReal.ofReal_pos.mpr (i.duration_pos _)).ne') (by simp)
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (V.nonneg _)).mpr lt)

theorem ManyBoxes.loss [Pattern.CylRules G.K] (hs : S.ManyBoxes) : S.Loss := by
  obtain ⟨q, h, hq⟩ := Pattern.exists_tightens_profile (Pattern.single (1 : G.Z) 1)
  have le (n) : 1 ≤ q n 1 := by simpa using (h.envelope n).le.2 1
  have ne (n) : q n ≠ 0 := by
    intro hn
    exact not_le.mpr zero_lt_one (by simpa [hn] using le n : (1:ℝ) ≤ 0)
  obtain ⟨n, hn⟩ := ((h.tendsto 1).eventually (gt_mem_nhds (a := 2) (by norm_num))).exists
  exact loss_lt sel hs (hq (n+3)) (hq (n+2)) (hq (n+1)) (hq n)
    (h.step _) (h.step _) (h.step _) (ne _) (ne _)
    (lt_of_lt_of_le (show q n 1 < 1 + 1 by norm_num; exact hn) (add_le_add (le _) (le _)))
