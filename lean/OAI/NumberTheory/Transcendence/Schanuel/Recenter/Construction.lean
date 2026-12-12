module
public import OAI.NumberTheory.Transcendence.Schanuel.Recenter.Flow

/-!
# Properties of the recentering
-/

noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Recenter.Proof

open StateSpace Broadcast Circuit CAT Filter
open scoped NNReal Topology

/-! ## Change of law estimate -/

lemma slope {Z : Type*} [MetricSpace Z] [Space Z] (p q : Ray Z)
    (C d : ℝ) (h : ∀ t : ℝ≥0, dist (p t) (q t) ≤ C + 2*t*d)
    (t : ℝ≥0) : dist (p t) (q t) ≤ dist (p 0) (q 0) + 2*t*d := by
  let f (s : ℝ≥0) := dist (p s) (q s) - 2*s*d
  have H (s) : f s ≤ ⨆ s, f s :=
    le_ciSup (f := f) ⟨C, by rintro _ ⟨s, rfl⟩; exact sub_le_iff_le_add.mpr (h s)⟩ s
  have M (r : Ray Z) (s : ℝ≥0) : r s = chord (r 0) (r (s+s)) halfTime := by
    apply eq_chord <;>
      rw [Ray.dist_eq, Ray.dist_zero] <;>
      simp [NNReal.dist_eq] <;> linarith
  have step : (⨆ s, f s) ≤ dist (p 0) (q 0) / 2 + (⨆ s, f s) / 2 := by
    apply ciSup_le
    intro s
    have h₁ := dist_chord_le (p 0) (p (s+s)) (q 0) (q (s+s)) halfTime
    rw [← M, ← M, coe_halfTime] at h₁
    have h₂ := H (s+s)
    dsimp [f] at h₂ ⊢
    linarith
  exact sub_le_iff_le_add.mp ((H t).trans (by linarith))

variable (B : Broadcast) {X Y : Type}
  [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y]

def delta (e : Equiv.Perm (X × X)) : ℝ :=
  √(width ↥(Set.range fun p => (e p).2 - p.2))

lemma early_bound (e : Equiv.Perm (X × X)) (a b : B X) (t : ℝ≥0) :
    dist (run e (a ⊠ heat B X t)) (b ⊠ heat B X t) ≤
      dist (run e (a ⊠ heat B X 0)) (b ⊠ heat B X 0) + 2*t*delta e := by
  let o := B.ghz X 0 0
  refine slope (((idle a).pack (heat B X)).map (isometry_run e)) ((idle b).pack (heat B X))
    (dist a o + dist o b) (delta e) ?_ t
  intro s
  let w := heat B X s
  have h : dist (run e (o ⊠ w)) (o ⊠ w) ≤ 2*s*delta e := by
    rw [dist_comm, delta]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (width_nonneg _)]
    exact (B.dist_run_split_sq_le e le_rfl s.coe_nonneg).trans_eq (by ring)
  change dist (run e (a ⊠ w)) (b ⊠ w) ≤ _
  refine (dist_triangle4 _ (run e (o ⊠ w)) (o ⊠ w) _).trans ?_
  rw [dist_run, dist_pack_right, dist_pack_right]
  linarith

lemma late_bound (p : B.old X ◇ B.young X ⇝ B.old X ◇ B.young X)
    (a b : B.Late (B.old X)) (t : ℝ≥0) :
    dist (run p (a ⊠ gold B X t)) (b ⊠ gold B X t) ≤
      dist (run p (a ⊠ gold B X 0)) (b ⊠ gold B X 0) + 2*t*delta p.e := by
  have l (s) := ((a.lim_rep.pack (B.lim_still (heat B X s))).run p).dist
    (b.lim_rep.pack (B.lim_still (heat B X s)))
  exact le_of_tendsto_of_tendsto' (l t) ((l 0).add_const _) fun _ =>
    early_bound B p.e _ _ t

omit [AddCommGroup X] [AddCommGroup Y] in
lemma run_gold (f : X ≃ Y) (t : ℝ≥0) :
    run (B.youngPerm f) (gold B X t) = gold B Y t := by
  change run _ (B.still (B.ghz X 0 t)) = B.still (B.ghz Y 0 t)
  rw [← B.still_run, B.run_ghz f t.coe_nonneg]

def gg (f : X ≃ Y) := B.youngPerm f ⨷ B.oldPerm f

/-- Correction for the additive defect of the coordinate change. -/
def corrG (f : X ≃ Y) :=
  invG (B.oldPerm f ⨷ B.youngPerm f) ⨟ g B X ⨟ gg B f ⨟ invG (g B Y)

lemma delta_corr (f : X ≃ Y) :
    delta (corrG B f).e =
      √(width ↥(Set.range fun p : X × X => f (p.1+p.2) - f p.1 - f p.2)) := by
  have h (a b : X) :
      ((corrG B f).e (f a, f b)).2 = f (a+b) - f a := by
    change -(f (f.symm (f a))) + f (f.symm (f a) + f.symm (f b)) = _
    rw [f.symm_apply_apply, f.symm_apply_apply]
    abel
  unfold delta
  congr 3
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    obtain ⟨a, rfl⟩ := f.surjective a
    obtain ⟨b, rfl⟩ := f.surjective b
    exact ⟨(a, b), congrArg (· - f b) (h a b).symm⟩
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    exact ⟨(f a, f b), congrArg (· - f b) (h a b)⟩

variable {B} {A : StateSpace} (m : B.LimitEmbedding A) [StateSpace.Facts]
  {x : A X} {v : A Y} {t : ℝ≥0}

lemma estimate (f : X ≃ Y) (hx : Caps 0 t x) (hv : Caps 0 t v) :
    dist (run (B.youngPerm f) (post m x)) (post m v) ≤ dist (run f x) v +
      2*t*√(width ↥(Set.range fun p : X × X => f (p.1+p.2) - f p.1 - f p.2)) := by
  have e (s) : dist (run (corrG B f)
      (run (B.oldPerm f) (m.put x) ⊠ gold B Y s)) (m.put v ⊠ gold B Y s) =
      dist (run (gg B f) (z m s x)) (z m s v) := by
    rw [corrG, run_seq, run_inv_par, run_inv]
    have e : run (invG (B.youngPerm f)) (gold B Y s) = gold B X s := by
      rw [← run_gold B f, run_inv]
    rw [e, run_seq, run_seq, ← dist_run (g B Y), run_inv']
    rfl
  have h := late_bound B (corrG B f) (run (B.oldPerm f) (m.put x)) (m.put v) t
  rw [delta_corr, e, e, z_initial m hx.lower, z_initial m hv.lower, gg, run_par,
    run_gold, dist_pack_left, ← m.put_run, m.dist_put] at h
  have hr : (r B X).map (isometry_run (gg B f)) = r B Y := by
    refine Ray.ext fun s => ?_
    change run _ (r B X s) = _
    rw [r_apply, gg, run_par, run_gold, run_anc]
    rfl
  have hf : dist (run (gg B f) (y m t x)) (y m t v) ≤
      dist (run (gg B f) (z m t x)) (z m t v) := by
    rw [y, y, ← Ray.flow_map (r B X) (isometry_run (gg B f)), hr]
    exact Ray.dist_flow_le ..
  rw [split m hx, split m hv, gg, run_par, run_anc, dist_pack_right] at hf
  exact hf.trans h

lemma warms (X : Type) [Alphabet X] [AddCommGroup X] (t : ℝ≥0) :
    post m (A.anchor X t) = B.still (B.ghz X 0 t) := by
  have h := split m (t := t) (x := A.anchor X t) (A.caps_anchor t.coe_nonneg le_rfl)
  have hg : run (B.keyG Equiv.addLeft) (B.anc X t ⊠ gold B X t) =
      B.anc X t ⊠ gold B X t :=
    B.run_keyG _ t.coe_nonneg le_rfl
  rw [y, z, m.put_anchor, g, run_seq, hg, run_swap, r, Ray.flow_pack, idle_flow, fresh_flow] at h
  exact (isometry_pack_right _).injective h.symm

/-! ## Products -/

section
variable {R S T V E F : B.Reg}

def zip (p : R ◇ T ⇝ E) (q : S ◇ V ⇝ F) :
    (R ◇ S) ◇ T ◇ V ⇝ E ◇ F :=
  assocG ⨟ idG ⨷ (invG assocG ⨟ swapG ⨷ idG ⨟ assocG) ⨟ invG assocG ⨟ p ⨷ q

omit [StateSpace.Facts] in
lemma zip_run (p : R ◇ T ⇝ E) (q : S ◇ V ⇝ F)
    (a : B.Late R) (b : B.Late S) (c : B.Late T) (d : B.Late V) :
    run (zip p q) ((a ⊠ b) ⊠ c ⊠ d) = run p (a ⊠ c) ⊠ run q (b ⊠ d) := by
  rw [zip, run_seq, run_assoc, run_seq, run_par, run_id, run_seq, run_seq, run_inv_assoc,
    run_seq, run_par, run_swap, run_id, run_assoc, run_inv_assoc, run_par]

end

lemma tensors (hx : Caps 0 t x) (hv : Caps 0 t v) :
    post m (x ⊠ v) = run (B.youngZip X Y) (post m x ⊠ post m v) := by
  let zo := B.oldZip X Y
  let zy := B.youngZip X Y
  have e : zip zo zy ⨟ g B (X × Y) = g B X ⨷ g B Y ⨟ zip zy zo := rfl
  have goldzip (s : ℝ≥0) :
      gold B (X × Y) s = run zy (gold B X s ⊠ gold B Y s) := by
    change B.still (B.ghz _ 0 s) = _
    rw [B.ghz_prod X Y s.coe_nonneg, B.still_pack]
    rfl
  have rz : ((r B X).pack (r B Y)).map (isometry_run (zip zy zo)) = r B (X × Y) := by
    refine Ray.ext fun s => ?_
    change run _ (r B X s ⊠ r B Y s) = _
    rw [r_apply, r_apply, r_apply, zip_run, goldzip, anc_prod]
  have hz : z m t (x ⊠ v) = run (zip zy zo) (z m t x ⊠ z m t v) := by
    rw [z, m.put_pack, goldzip, ← zip_run zo zy, ← run_seq, e, run_seq, run_par]
    rfl
  have hy : y m t (x ⊠ v) = run (zip zy zo) (y m t x ⊠ y m t v) := by
    rw [y, hz, ← rz, Ray.flow_map, Ray.flow_pack]
    rfl
  rw [split m (hx.pack hv), split m hx, split m hv, zip_run, anc_prod] at hy
  exact (isometry_pack_right _).injective hy

/-! ## W centers -/

omit [StateSpace.Facts] in
lemma pack_fixed {R S : B.Reg} (b : B.Late S) : WMap (fun a : B.Late R => a ⊠ b) where
  continuous := (isometry_pack_right b).continuous
  map f h e := by
    have m := PreservesInterpolation.wMap_pack.map f (ContinuousMap.const _ b) h e
    rw [wCenter_const] at m
    exact m

lemma centers (f : C(Circle, A X)) (hf : ∀ s, Caps 0 t (f s))
    (h : C(Circle, B.Late (B.young X))) (hh : ∀ s, post m (f s) = h s) :
    post m (wCenter f) = wCenter h := by
  have hz : WMap (z m t (X := X)) :=
    (PreservesInterpolation.wMap_run (g B X)).comp ((pack_fixed (gold B X t)).comp m.wMap_put)
  let zz : C(Circle, _) := ⟨_, hz.continuous.comp f.continuous⟩
  let yy : C(Circle, _) := ⟨_, (pack_fixed (B.anc X 0)).continuous.comp h.continuous⟩
  have e (s : Circle) : dist (zz s) (yy s) = t*(r B X).speed := by
    change dist (z m t (f s)) (h s ⊠ B.anc X 0) = _
    rw [← hh, ← split m (hf s), y, Ray.dist_flow]
  apply (isometry_pack_right (B.anc X 0)).injective
  dsimp only
  rw [← split m (caps_wCenter f hf)]
  refine ((r B X).eq_flow ?_ ?_).symm
  · rw [hz.map f zz (fun _ => rfl), (pack_fixed _).map h yy (fun _ => rfl)]
    simpa [e] using dist_wCenter_le zz yy
  · rw [r_z m (caps_wCenter f hf), sub_self, r, Ray.bus_pack, idle_bus,
      ← ancLine_apply, Line.neg_bus]
    simp

def build : Recenter B A where
  send := post m
  dist_send hx hv := iso m (t := ⟨_, hx.ordered⟩) hx hv
  send_pack hx hv := tensors m (t := ⟨_, hx.ordered⟩) hx hv
  send_anchor X _ _ _ ht := warms m X ⟨_, ht⟩
  send_wCenter f hf := centers m (t := ⟨_, (hf 1).ordered⟩) f hf
  run_estimate hx hv f := estimate m (t := ⟨_, hx.ordered⟩) f hx hv

end OAI.NumberTheory.Transcendence.Schanuel.Recenter.Proof

namespace OAI.NumberTheory.Transcendence.Schanuel

public theorem Recenter.Laws.of_estimates [StateSpace.Facts] : Recenter.Laws where
  supplies m := ⟨Recenter.Proof.build m⟩

end OAI.NumberTheory.Transcendence.Schanuel
