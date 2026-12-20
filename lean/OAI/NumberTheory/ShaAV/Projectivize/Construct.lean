module

public import OAI.NumberTheory.ShaAV.Projectivize.Coordinates
import OAI.NumberTheory.ShaAV.Projectivize.Translated
import OAI.NumberTheory.ShaAV.PV.Forms

/-!
# Constructing projective coordinates

Conclude the moving-coefficients argument: the panels yield projective
coordinates; the decoding rule gives injectivity and local inverses.
-/

namespace SAV.Projectivize.Chart

open Filter MvPolynomial

variable {G : Type} [AddCommGroup G] [TopologicalSpace G]
variable {B : Chart G} {d : Frame B} {t : Box d.J d.σ} {x : G}
variable {v : t.Index → ℂ}

lemma presents_smul (h : d.Presents x (t.form v)) (c : ℂ) :
    d.Presents x (t.form (c • v)) := by
  intro i j
  simp only [Function.comp_apply, Box.form_smul, map_mul]
  rw [mul_left_comm, mul_left_comm (d.entries x j)]
  exact congrArg _ (h i j)

lemma Shows.presents (h : B.Shows d.Presents t x v) :
    d.Presents x (t.form v) := by
  obtain ⟨a, ha, P, e, hP⟩ := h
  rw [← funext e]
  exact hP x ha

lemma Shows.smul (h : B.Shows d.Presents t x v) (c : ℂ) :
    B.Shows d.Presents t x (c • v) := by
  obtain ⟨a, ha, P, e, hP⟩ := h
  refine ⟨a, ha, fun i => C c * P i, fun i => ?_, fun y hy => ?_⟩
  · rw [map_mul, eval_C, e]
    rfl
  · simp only [map_mul, eval_C]
    exact presents_smul (hP y hy) c

lemma Shows.map {σ : ℂ ≃+* ℂ} {g : G ≃+ G}
    (h : B.Shows d.Presents t x v) (hg : B.Compatible σ g) :
    B.Shows d.Presents t (g x) (σ ∘ v) := by
  obtain ⟨a, ha, P, e, hP⟩ := h
  refine ⟨g a, by rwa [← map_add, hg.mem],
    fun i => MvPolynomial.map (σ : ℂ →+* ℂ) (P i), ?_, ?_⟩
  · intro i
    rw [← map_add, hg.coord _ ha, Function.comp_apply, ← e]
    exact (map_eval (σ : ℂ →+* ℂ) _ (P i)).symm
  intro y
  obtain ⟨y, rfl⟩ := g.surjective y
  rw [← map_add, hg.mem]
  intro hy
  have hv :
      (fun i => eval (B.c (g (y+a))) (MvPolynomial.map (σ : ℂ →+* ℂ) (P i))) =
      (σ : ℂ →+* ℂ) ∘ (fun i => eval (B.c (y+a)) (P i)) := by
    rw [hg.coord _ hy]
    exact funext fun i => (map_eval (σ : ℂ →+* ℂ) _ (P i)).symm
  rw [hv, funext (t.form_map _ _)]
  exact (hP y hy).map hg

lemma Shows.inj {y : G} (hx : B.Shows d.Presents t x v)
    (hy : B.Shows d.Presents t y v) (hn : v ≠ 0) : x = y := by
  obtain ⟨z, hz, hxz, hyz, hd⟩ := (B.generic_U.and
    (((B.tendsto_leftSub x).eventually B.generic_U).and
    (((B.tendsto_leftSub y).eventually B.generic_U).and
    (hx.presents.generic_ne (t.form_ne hn))))).exists
  have : x - z = y - z := B.inj hxz hyz (funext fun i => by
    apply mul_left_cancel₀ hd
    rw [hx.presents.recover hz hxz, hy.presents.recover hz hyz])
  exact sub_left_inj.mp this

lemma expressions (t : Box d.J d.σ) (z : G) (i : B.ι) :
    ∃ p q : MvPolynomial t.Index ℂ, ∀ v : t.Index → ℂ,
      eval v p = d.num z i (t.form v) ∧ eval v q = d.den z (t.form v) := by
  let P (j) : MvPolynomial t.Index ℂ := ∑ n ∈ (t.terms j).attach,
    X ⟨j, n⟩ * C (n.val.prod fun i k => (B.c z ∘ d.coord) i ^ k)
  have he (v) (j) : eval v (P j) = eval (B.c z ∘ d.coord) (t.form v j) := by
    simp only [P, Box.form, map_sum, map_mul, eval_X, eval_C, eval_monomial]
  refine ⟨∑ k, P (some (i,k)) * C ((d.word k).map (B.c z)).prod, P none,
    fun v => ⟨?_, he v none⟩⟩
  simp only [map_sum, map_mul, he, eval_C, Frame.num]

lemma GoodBox.normalized [Fintype t.Index] [LinearOrder t.Index]
    (H : B.GoodBox d.Presents t) (x : G) :
    ∃ v, B.Shows d.Presents t x v ∧ PV.Normalized v := by
  obtain ⟨a, ha⟩ := B.move x
  obtain ⟨P, hn, hP⟩ := H.cover x a ha
  obtain ⟨v, c, hv, he⟩ := PV.exists_smul_normalized hn
  have h : B.Shows d.Presents t x (c • v) := ⟨a, ha, P, congrFun he, hP⟩
  have hc : c ≠ 0 := fun hz => hn (by rw [he, hz, zero_smul])
  exact ⟨v, by simpa only [inv_smul_smul₀ hc] using h.smul c⁻¹, hv⟩

public theorem coordinates (B : Chart G) : Nonempty (Coordinates B) := by
  obtain ⟨d⟩ := B.frame
  obtain ⟨t, H⟩ := d.moving.goodBox
  letI : Fintype t.Index := Fintype.ofFinite _
  letI : LinearOrder t.Index := IsWellOrder.linearOrder WellOrderingRel
  choose e he hn using H.normalized
  refine ⟨⟨t.Index, e, hn, ?_, ?_, ?_, ?_⟩⟩
  · intro σ g hg x
    refine (hn _).ext ?_ (H.unique (he _) ((he x).map hg))
    obtain ⟨i, hi, hj⟩ := hn x
    exact ⟨i, by simp [hi], fun j h => by simp [hj j h]⟩
  · intro x y hxy
    exact (he x).inj (hxy.symm ▸ he y) (hn x).ne_zero
  · intro x a ha
    obtain ⟨P, hp, hP⟩ := H.cover x a ha
    exact ⟨P, hp, fun y hy => H.unique (he y) ⟨a, hy, P, fun _ => rfl, hP⟩⟩
  · intro x
    obtain ⟨z, hz, hxz, hd⟩ := (B.generic_U.and
      (((B.tendsto_leftSub x).eventually B.generic_U).and
      ((he x).presents.generic_ne (t.form_ne (hn x).ne_zero)))).exists
    refine ⟨-z, by rwa [← sub_eq_add_neg], fun i => ?_⟩
    obtain ⟨p, q, h⟩ := expressions t z i
    refine ⟨p, q, by rwa [(h _).2], fun y hy c => ?_⟩
    rw [← sub_eq_add_neg] at hy ⊢
    rw [(h _).2, (h _).1]
    exact ((he y).smul c).presents.recover hz hy _

end SAV.Projectivize.Chart
