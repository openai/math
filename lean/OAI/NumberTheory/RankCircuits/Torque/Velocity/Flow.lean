module

public import OAI.NumberTheory.RankCircuits.Torque.Velocity.Gate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Velo

open Arena Growth NSA St
variable {g : Scale} {A : Arena g} {V : A.Obj}


namespace Focus
variable {C : Focus V} {X : V.Pt} {x : C.Tang} {U W : V.Pt}
variable {t s : ℝ}

lemma D_push_le (u : U.UI 0) (w : W.UI 0) (x y : C.Tang) :
    D (C.push U u x) (C.push W w y) ≤ D x y + (sts (U.d W))^2 +
      2*((C.beta U x - C.beta U y) + (C.beta W y - C.beta W x)) := by
  have m := (u.trans w.symm).bdd (by trop [C.mass])
  shadow_part g.R [(x.rep.push u).D (y.rep.push w), x.rep.D y.rep, m,
    x.rep.betaDiff y.rep (C.norm_bdd u), y.rep.betaDiff x.rep (C.norm_bdd w)]
  trop [x.out.d_add_sq y.out U W]

lemma d_push (u : U.UI 0) (x : C.Tang) :
    HasSt ((x.out+U).d x.out) (sts U.norm) := by
  have e : (x.out+U).d x.out = U.norm := by
    apply (sq_eq_sq₀ (by trop) (by trop)).mp
    flat x.out U
    ring
  rw [e]
  exact has_sts (C.norm_bdd u)


variable {P : Plane C.Tang} {f l : Label}

lemma D_push_ge (u : U.UI 0) (w : W.UI 0)
    (a : P.Active (C.beta U)) (b : P.Active (C.beta W)) (p : PL f) (q : PL l) :
    let x := P.render f; let y := P.render l
    D x y + (sts U.norm - sts W.norm)^2 +
      2*((C.beta U x - C.beta U y) + (C.beta W y - C.beta W x)) ≤ D (C.push U u x) (C.push W w y) := by
  intro x y
  have r : D (C.push U u x) y + D (C.push W w y) x ≤ D x y + D (C.push U u x) (C.push W w y)
      + 2*sts U.norm*sts W.norm := by
    shadow_part g.R [(x.rep.push u).D y.rep,(y.rep.push w).D x.rep,x.rep.D y.rep,
      (x.rep.push u).D (y.rep.push w),d_push u x,d_push w y]
    apply AlmostLE.of_le
    have j := (x.out+U).d_quad x.out (y.out+W) y.out
    rw [Pt.d_comm x.out (y.out+W)] at j
    rwa [add_comm (x.out.d y.out ^ 2)]
  dsimp only [x,y] at *
  rw [(C.push_ok u).D_render a p q,(C.push_ok w).D_render b q p,
    D_sym (P.render l) (P.render f)] at r
  linear_combination r

lemma scaled (u : U.UI 0) (t : ℝ) : (g.ofReal t • U).UI 0 := by
  simpa using u.smul (by trop : g.ofReal t ≼ 1)

/-- Add t times a gate (negative t clipped to zero). -/
def flow (C : Focus V) (U : V.Pt) (u : U.UI 0) (t : ℝ) :=
  C.push _ (scaled u t)


lemma Tang.Seen.flow (h : x.Seen X) (u : U.UI 0) (t : ℝ) :
    (C.flow U u t x).Seen (X + g.ofReal t • U) := h.push _

@[simp] lemma flow_zero (u : U.UI 0) (x : C.Tang) :
    C.flow U u 0 x = x := by
  have h := x.rep.flow u 0
  rw [St.cast_zero,Pt.zero_smul_pt,Pt.add_zero_pt] at h
  exact h.unique x.rep

lemma scaled_norm (C : Focus V) (u : U.UI 0) (ht : 0 ≤ t) :
    sts (g.ofReal t • U).norm = t*sts U.norm := by
  shadow_part g.R at ht
  shadow_part g.R [C.norm_bdd u, C.norm_bdd (scaled u t)]
  rw [Pt.norm_smul, max_eq_left ht]
  exact .refl _

lemma scaled_d_sq (C : Focus V) (u : U.UI 0) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    sts ((g.ofReal t • U).d (g.ofReal s • U)) ^ 2 = (t-s)^2 * sts U.norm ^ 2 := by
  shadow_part g.R at ht
  shadow_part g.R at hs
  shadow_part g.R [C.norm_bdd u, ((scaled u t).trans (scaled u s).symm).bdd (by trop [C.mass])]
  have h : (g.ofReal t • U).d (g.ofReal s • U) ^ 2 = (g.ofReal t-g.ofReal s)^2 * U.norm ^ 2 := by
    flat U
    rw [max_eq_left ht,max_eq_left hs]
    ring
  rw [h]
  exact .refl _

lemma scaled_beta (u : U.UI 0) (ht : 0 ≤ t) (x : C.Tang) :
    C.beta (g.ofReal t • U) x = t*C.beta U x := by
  shadow_part g.R at ht
  simpa only [(HasSt.ofReal g t).sts_eq] using beta_smul (C.norm_bdd u) ht (by trop) x

lemma scaled_active (u : U.UI 0) (a : P.Active (C.beta U)) (ht : 0 ≤ t) :
    P.Active (C.beta (g.ofReal t • U)) := by
  shadow_part g.R at ht
  exact active_smul (C.norm_bdd u) a ht (by trop)

lemma D_flow (u : U.UI 0) (a : P.Active (C.beta U)) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (p : PL f) (q : PL l) :
    D (C.flow U u t (P.render f)) (C.flow U u s (P.render l)) =
      D (P.render f) (P.render l) + (t-s)^2 * sts U.norm^2
      + 2*(t-s)*(C.beta U (P.render f) - C.beta U (P.render l)) := by
  unfold flow
  apply le_antisymm
  · refine (D_push_le _ _ _ _).trans ?_
    simp only [scaled_d_sq C u ht hs,scaled_beta u ht,scaled_beta u hs]
    exact le_of_eq (by ring)
  · refine le_trans ?_ (D_push_ge _ _ (scaled_active u a ht) (scaled_active u a hs) p q)
    simp only [scaled_norm C u ht,scaled_norm C u hs,scaled_beta u ht,scaled_beta u hs]
    exact le_of_eq (by ring)

lemma flow_chord (u : U.UI 0) (a : P.Active (C.beta U)) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (p : PL f) (q : PL l) {r} (hr : UnitSeg r) :
    seg (C.flow U u t (P.render f)) (C.flow U u s (P.render l)) r =
      C.flow U u ((1-r)*t+r*s) (P.render (fun z => (1-r)*f z+r*l z)) := by
  have h := (p.scale (1-r)).add (q.scale r)
  have m : 0 ≤ (1-r)*t+r*s :=
    add_nonneg (mul_nonneg hr.compl.1 ht) (mul_nonneg hr.1 hs)
  have lin : C.beta U (P.render (fun z => (1-r)*f z+r*l z)) =
      (1-r)*C.beta U (P.render f)+r*C.beta U (P.render l) :=
    (a.add (p.scale _) (q.scale _)).trans (congrArg₂ _ (a.scale p (1-r)) (a.scale q r))
  apply eq_of_D
  refine (cat _ _ _ hr).trans ?_
  rw [D_flow u a ht m p h,D_flow u a hs m q h,D_flow u a ht hs p q,lin,P.render_seg p q hr,
      D_sym (P.render f) (seg _ _ _), D_sym (P.render l) (seg _ _ _)]
  have v := mul_le_mul_of_nonneg_left (D_seg_left (P.render f) (P.render l) hr) hr.compl.1
  have w := mul_le_mul_of_nonneg_left (D_seg_right (P.render f) (P.render l) hr) hr.1
  linear_combination v+w

lemma flow_sup (u : U.UI 0) (a : P.Active (C.beta U)) (ht : 0 ≤ t)
    (p : PL f) (q : PL l) :
    C.flow U u t (P.render f) ⊔ C.flow U u t (P.render l) =
      C.flow U u t (P.render (fun z => max (f z) (l z))) :=
  ((C.push_ok (scaled u t)).sup (scaled_active u a ht) p q).symm

lemma flow_inf (u : U.UI 0) (a : P.Active (C.beta U)) (ht : 0 ≤ t)
    (p : PL f) (q : PL l) :
    C.flow U u t (P.render f) ⊓ C.flow U u t (P.render l) =
      C.flow U u t (P.render (fun z => min (f z) (l z))) :=
  ((C.push_ok (scaled u t)).inf (scaled_active u a ht) p q).symm

lemma flow_shift (u : U.UI 0) (t : ℝ) (x : C.Tang) (c : ℝ) :
    C.flow U u t (shift x c) = shift (C.flow U u t x) c := by
  have h := (x.rep.shift c).flow u t
  rw [Pt.shift_add] at h
  exact h.unique ((x.rep.flow u t).shift c)

lemma tr_flow (u : U.UI 0) (ht : 0 ≤ t) (x : C.Tang) :
    tr (C.flow U u t x) = tr x + t*sts U.tr := by
  shadow_part g.R at ht
  shadow_part g.R [(x.rep.flow u t).tr,x.rep.tr,C.tr_bdd (C.norm_bdd u)]
  rw [Pt.tr_add,Pt.tr_smul,max_eq_left ht]
  trop

end Focus
end OAI.NumberTheory.RankCircuits.Velo
