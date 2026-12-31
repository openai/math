module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Screen
public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Train
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Mass
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.Pattern.Leading

/-!
# Cost equals the moment form
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

variable {R : Roster} {S : Shape R}

open AG Space Rialto Moment MvPolynomial

section

variable {ι : Type} {m : ℕ} {p q : Regalia ι}
  {K : Type*} [CommRing K] [Algebra ℚ K] {x : ι → K} (s : K →ₗ[ℚ] ℚ)

private lemma bridge_zero (train : p.train x = q.train x) (r : Plane ι) (h : Plane ι) :
    income x s (lower m h ((p.normal hor (-ver) - q.normal hor (-ver)) * r)) = 0 := by
  rw [Regalia.bridge_sum, Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  let inc : Leaf ι →ₐ[ℚ] Plane ι := place.restrictScalars ℚ
  have inc_map (w : MvPolynomial ι ℚ) : aeval hor w = place (aeval X w) := by
    have e : inc.comp (aeval X) = aeval hor := by ext; simp [inc]
    exact DFunLike.congr_fun e.symm w
  rw [inc_map, mul_assoc, mul_comm (place _), lower_place]
  exact income_zero x s (Regalia.bridge_coeff train j) _


private lemma income_agree (train : p.train x = q.train x)
    (ph : Upright m (p.normal hor (-ver))) (qh : Upright m (q.normal hor (-ver)))
    {n : ℕ} {y : Plane ι} (hy : IsHomogeneous y n) :
    income x s (lower m (p.normal hor (-ver)) y) =
    income x s (lower m (q.normal hor (-ver)) y) := by
  refine (ph.mul upright_ver).induction hy (by simp) ?_ ?_ ?_ ?_
  · intro a b ha hb; simp [ha,hb]
  · intro v a ha; simp [ha]
  · intro j ls hj _
    rw [← place_list_X, lower_place, lower_place,
      ph.lower_ver (by omega), qh.lower_ver (by omega)]
  · intro j ls _
    rw [ph.lower_zero,map_zero]
    have h := bridge_zero (m := m) s train (ver * (ver ^ j * (ls.map hor).prod)) (q.normal hor (-ver))
    rwa [sub_mul, ← mul_assoc, ← mul_assoc (q.normal ..), map_sub,
      qh.lower_zero, sub_zero, eq_comm] at h

private lemma upright (h : p.Homog m) (u : p.Monic m) :
    Upright m (p.normal hor (-ver)) where
  homogeneous := h.homogeneous_normal _ homogeneous_hor _ homogeneous_ver.neg
  apex := by
    change (readout 0 ver).toRingHom _ = _
    rw [p.map_normal]
    simp [Function.comp_def]
    change p.normal 0 _ = _
    simp [u.normal_empty]

end

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]
  {c : S.Center} {z : c.Quill}

private lemma form_ext {ι : Type} {n : ℕ} {F G : StencilForm n (Width ι)}
    (h : ∀ ls, F.table ls = G.table ls) : F = G := by
  cases F; cases G
  exact StencilForm.mk.injEq .. |>.mpr (funext h)

/-- Agreement on C suffices for the full cost form. -/
lemma centerForm_agree {p q : Regalia S.Panel}
    (hp : p.Homog z.m) (mp : p.Monic z.m) (hq : q.Homog z.m) (mq : q.Monic z.m)
    (train : p.train ((c.trim z).highC c.idx) = q.train ((c.trim z).highC c.idx)) :
    c.centerForm z p = c.centerForm z q := by
  apply form_ext
  intro ls
  simp only [centerForm]
  split
  · exact income_agree _ train (upright hp mp) (upright hq mq) (homogeneous_lines ls)
  · rfl


private lemma lower_cost {ι : Type} [Finite ι] {n : ℕ} {P : Pattern ι}
    (h : P.Sound n) (F : StencilForm n (Width ι))
    (s : Leaf ι →ₗ[ℝ] ℝ)
    (base : ∀ ls : List ι, ls.length = P.m →
      s (ls.map X).prod = (P.form F).lead P.m (ls.map Regalia.kronecker))
    {ls : List (Width ι)} (hl : ls.length = n) :
    s (lower P.m (P.north * P.east) (ls.map line).prod) = (P.form F).table ls := by
  have I (v : Leaf ι) (hv : IsHomogeneous v P.m) :
      s v = Moment.pair (P.form F) (ver ^ P.m * place v) := by
    refine list_induction hv (by simp) ?_ ?_ ?_
    · intro x y _ _ hx hy; simp [mul_add,hx,hy]
    · intro r x _ hx; simp [hx]
    · intro a e
      rw [base a e, StencilForm.lead, ← pair_lines, List.map_append, List.prod_append,
        mul_comm (ver ^ _)]
      simp [List.map_map, Function.comp_def, line_hor, leaf_kron]
  have hv := h.upright.lower_homogeneous (homogeneous_lines ls)
  rw [hl, h.dim, two_mul, Nat.add_sub_cancel] at hv
  rw [I _ hv, Pattern.pair_form h, revolve_place, revolve_top h.upright, Pattern.table_form h]
  rfl


variable
  [TileOrientation R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E] [JetOrientation R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E] [ChartChow R.k] [ChernAPI R.k]
  [ReelBase R] [ReelLegend R]
  [CourtAPI] [MassAPI R.k] [FlatAPI R.k] [CycleAPI R.k]
  [Mosaic.MossVelvetLaw R.p R.k R.n R.E]
  {q : c.Ink} {l : ℕ}

lemma Tiara.cost (d : c.Radium l) (t : c.Tiara z q) :
    c.centerForm z t.maker = t.pattern.form (d.P.form d.B) := by
  have mul : t.maker.normal hor (-ver) = t.pattern.north * t.pattern.east := by
    unfold maker Regalia.normal
    rw [map_mul]
    rfl
  apply form_ext
  intro ls
  simp only [centerForm,mul,← t.m]
  split
  case isFalse h => exact ((t.pattern.form _).vanish h).symm
  case isTrue h =>
    refine lower_cost t.sound _ _ ?_ h
    have base : t.pattern.Picks (d.P.form d.B) d.z := fun a e => d.lead a (e.trans t.tile)
    have g : t.pattern.g = c.blended q := t.normal
    intro a e
    rw [Pattern.lead t.sound (by rw [t.tile]; exact d.tips) base e, g, d.price t.spec,
      ← proceeds_card]
    simp [map_list_prod,List.map_map,Function.comp_def]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
