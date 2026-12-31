module

public import OAI.NumberTheory.Langlands.LatticeModifications.Writ
public import OAI.NumberTheory.Langlands.AG.BevAPI.BevAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Regalia
public import OAI.NumberTheory.Langlands.LatticeModifications.BSCourt
public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.Chern

/-!
# Making Regalia for a Marker
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto

open MvPolynomial
variable {ι : Type}

section
variable {r : ℕ} (c : MvPolynomial ι ℚ) (a : Fin (r-1) → MvPolynomial ι ℚ)
  {R : Type*} [CommRing R] [Algebra ℚ R]

private def garland : Regalia ι :=
  ⟨rename some c + (-X none)^r +
    ∑ j, rename some (a j) * (-X none)^(r-1-j.val)⟩

private lemma normal_garland (x : ι → R) (d : R) :
    (garland c a).normal x d = aeval x c + (-d)^r +
      ∑ j, aeval x (a j) * (-d)^(r-1-j.val) := by
  simp [garland, Regalia.normal, aeval_rename]
  rfl

private lemma normal_zero_garland (pos : 0 < r) (x : ι → R) :
    (garland c a).normal x 0 = aeval x c := by
  rw [normal_garland, neg_zero, zero_pow pos.ne', add_zero, Finset.sum_eq_zero, add_zero]
  intro j _
  rw [zero_pow (by omega), mul_zero]

private lemma garland_ok (pos : 0 < r) (hc : c.IsHomogeneous r)
    (ha : ∀ j, (a j).IsHomogeneous (j.val+1)) :
    (garland c a).Homog r ∧ (garland c a).Monic r := by
  constructor
  · have d n : ((-X (none : Option ι) : MvPolynomial _ ℚ)^n).IsHomogeneous n := by
      simpa using (isHomogeneous_X ℚ (none : Option ι)).neg.pow n
    refine (hc.rename_isHomogeneous.add (d _)).add
      (.sum _ _ _ fun j _ => ?_)
    convert (ha j).rename_isHomogeneous.mul (d (r-1-j.val)) using 1
    omega
  · have z {p : MvPolynomial ι ℚ} {n} (hp : p.IsHomogeneous n) (h : 0 < n) :
        aeval (0 : ι → MvPolynomial Unit ℚ) p = 0 := by
      ext j
      change _ = (0 : ℚ)
      by_contra t
      have g (i : ℕ) := hp.aeval (0 : ι → MvPolynomial Unit ℚ)
        (fun _ => isHomogeneous_zero _ _ i) t
      have := (g 0).symm.trans (g 1)
      omega
    rw [Regalia.Monic, normal_garland, z hc pos, zero_add, Finset.sum_eq_zero, add_zero]
    intro j _
    rw [z (ha j) (by omega), zero_mul]
end

open AG Space _root_.CategoryTheory

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]

private lemma generate_alt {X : Space k} {d : ℕ} {J : Type} {L : J → QC.Line X}
    (p : Panorama X d L) (idx : J ≃ ι) {x : A X} {i : ℕ} (h : x.HasDegree i) :
    ∃ c : MvPolynomial ι ℚ, c.IsHomogeneous i ∧ aeval (fun t => c1 (L (idx.symm t))) c = x := by
  obtain ⟨c,hc,rfl⟩ := p.generate h
  refine ⟨rename idx c, hc.rename_isHomogeneous, ?_⟩
  simp [aeval_rename, Function.comp_def]

variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}

set_option backward.isDefEq.respectTransparency.types false in
private lemma graph_exists [CourtAPI] [MassAPI k] [FlatAPI k] (z : P.Marker a k) :
    ∃ g : A (P.castSpace a k), g.HasDegree z.gap ∧
      (flatOp (toPt (P.castSpace a k))).thenAs g (Category.id_comp _) =
      (flatOp (toPt z.C)).post z.ι rfl := by
  have s := (P.cast_panorama a k).bsmooth.strong
  refine ⟨_, ?_, s.then_divide (.id _) _ _⟩
  convert s.divide_degree (.id _) (Category.id_comp _) (z.panorama.bsmooth.flat.degree.post _) using 1
  rw [z.castDim]; omega

omit [Orientation k] in
private lemma pull_eval {X Y : Space k} (f : Y ⟶ X) (x : ι → A X) (p : MvPolynomial ι ℚ) :
    aeval (A.pull f ∘ x) p = A.pull f (aeval x p) :=
  congrArg (· p) (comp_aeval x (A.pull f)).symm

lemma marker_writ [CourtAPI] [MassAPI k] [FlatAPI k] [ChernAPI k] [BevAPI k]
    (z : P.Marker a k) (idx : P.Panel ≃ ι) : ∃ B, z.Writ idx B := by
  have t := P.cast_court a k
  have := t.qp
  have := z.court.qp
  obtain ⟨g,deg,graph⟩ := graph_exists z
  obtain ⟨c,hc,ec⟩ := generate_alt (P.cast_panorama a k) idx deg
  change aeval (z.high idx) c = g at ec
  obtain ⟨b,bd,hb⟩ := BevAPI.monic z.closed z.court.smooth t.smooth z.court.fibers
    (z.castDim ▸ t.fibers) z.gap_pos g graph
  have lift (j : Fin (z.gap-1)) : ∃ d : MvPolynomial ι ℚ, d.IsHomogeneous (j.val+1) ∧
      A.pull z.ι (aeval (z.high idx) d) = b j := by
    obtain ⟨d,hd,q⟩ := generate_alt z.panorama idx (i := j.val+1) (x := b j)
      (by simpa using bd j)
    refine ⟨d,hd,?_⟩
    rw [← pull_eval, ← q]
    simp only [c1_pull]
    rfl
  choose d hd eq using lift
  obtain ⟨h,m⟩ := garland_ok c d z.gap_pos hc hd
  refine ⟨_, h, m, ?_, ?_⟩
  · rw [normal_zero_garland c d z.gap_pos, ec, graph]
  · intro Q m cuts
    rw [normal_garland, neg_neg]
    simp only [pull_eval, ec]
    exact hb _ eq m cuts

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto
