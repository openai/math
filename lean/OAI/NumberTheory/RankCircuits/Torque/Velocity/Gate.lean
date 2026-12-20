module

public import OAI.NumberTheory.RankCircuits.Torque.Velocity.Realize
public import OAI.NumberTheory.RankCircuits.Torque.Velocity.Push

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Velo

open Arena Growth NSA St
variable {g : Scale} {A : Arena g} {V : A.Obj}


namespace Focus
variable {C : Focus V} {X Y : V.Pt} {x y : C.Tang}
variable {U : V.Pt}

/-- Pairing against a gate (of bounded norm), centered at base. -/
def beta (C : Focus V) (U : V.Pt) (x : C.Tang) :=
  sts (x.out.pair U - C.center.pair U)

lemma Tang.Seen.beta (h : x.Seen X) (u : U.norm ≼ 1) :
    HasSt (X.pair U - C.center.pair U) (C.beta U x) := by
  apply (has_sts (by
    trop [x.rep.bdd (seen_zero C), x.out.abs_pair_sub C.center U])).of_approx
  trop [h.to_out, X.abs_pair_sub x.out U]

lemma Tang.Seen.betaDiff (h : x.Seen X) (k : y.Seen Y) (u : U.norm ≼ 1) :
    HasSt (X.pair U - Y.pair U) (C.beta U x - C.beta U y) := by
  simpa using (h.beta u).sub (k.beta u)

lemma tilt_beta (C : Focus V) (u : U.norm ≼ 1) : Tilt (C.beta U) where
  zero := by
    shadow_part g.R [(Tang.seen_zero C).beta u]
    trop
  conc x y {t} ht := by
    shadow_part g.R [(x.rep.seg y.rep t).beta u, x.rep.beta u, y.rep.beta u]
    apply AlmostLE.of_le
    linear_combination x.out.pair_seg y.out U (ht.cast g).1 (ht.cast g).2

  modular x y := by
    shadow_part g.R [(x.rep.inf y.rep).beta u, (x.rep.sup y.rep).beta u, x.rep.beta u, y.rep.beta u]
    have h := x.out.pair_sort U y.out U
    rw [inf_idem,sup_idem] at h
    trop

lemma tr_bdd (C : Focus V) (u : U.norm ≼ 1) : U.tr ≼ 1 := by
  have h := U.abs_tr_sub 0
  rw [Pt.d_zero, Pt.tr_zero] at h
  trop [C.mass, V.mass.sqrt_props]

lemma beta_shift (u : U.norm ≼ 1) (x : C.Tang) (c : ℝ) :
    C.beta U (shift x c) = C.beta U x + c * sts U.tr := by
  shadow_part g.R [(x.rep.shift c).beta u, x.rep.beta u, C.tr_bdd u]
  rw [Pt.shift_pair]
  trop

lemma norm_bdd (C : Focus V) (u : U.UI 0) : U.norm ≼ 1 := u.bdd (by trop [C.mass])

def push (C : Focus V) (U : V.Pt) (u : U.UI 0) (x : C.Tang) : C.Tang :=
  C.proj (x.out + U) (by simpa using x.out_ui.add u)

lemma Tang.Seen.push (h : x.Seen X) (u : U.UI 0) :
    (C.push U u x).Seen (X+U) := by
  change (X+U).d (x.out+U) ≺ 1
  trop [h.to_out, X.d_add_right x.out U]


lemma push_ok (C : Focus V) (u : U.UI 0) :
    Push (C.beta U) (C.push U u) ((sts U.norm)^2) where
  mono _ _ l := by
    obtain ⟨_,_,h,k,m⟩ := Tang.reps_le l
    exact (h.push u).mono (k.push u) (Pt.add_le_add_pt m le_rfl)
  bound x y := by
    shadow_part g.R [(x.rep.push u).D (y.rep.push u), x.rep.D y.rep]
    exact AlmostLE.of_le (pow_le_pow_left₀ (by trop) (Pt.d_add_right ..) _)
  fixed x := by
    shadow_part g.R [(x.rep.push u).D x.rep,C.norm_bdd u]
    have h : (x.out+U).d x.out ^ 2 = U.norm ^ 2 := by
      flat x.out U
      ring
    rw [h]; exact .refl _
  upper x y := by
    have m := C.norm_bdd u
    shadow_part g.R [(x.rep.push u).D y.rep,x.rep.D y.rep,m,x.rep.betaDiff y.rep m]
    apply AlmostLE.of_le
    simpa using x.out.d_add_sq y.out U 0

lemma tr_push (u : U.UI 0) (x : C.Tang) :
    tr (C.push U u x) = tr x + sts U.tr := by
  shadow_part g.R [(x.rep.push u).tr, x.rep.tr, C.tr_bdd (C.norm_bdd u)]
  rw [Pt.tr_add]
  trop


lemma beta_smul (u : U.norm ≼ 1) {t : g.R} (p : 0 ≤ t) (m : t ≼ 1) (x : C.Tang) :
    C.beta (t • U) x = sts t * C.beta U x := by
  have n : (t • U).norm ≼ 1 := by rw [Pt.norm_smul]; trop
  shadow_part g.R [m,x.rep.beta n,x.rep.beta u]
  rw [Pt.pair_smul,Pt.pair_smul,max_eq_left p,mul_sub]
  exact .refl _

lemma active_smul {P : Plane C.Tang} (u : U.norm ≼ 1) (a : P.Active (C.beta U)) {t : g.R}
    (p : 0 ≤ t) (m : t ≼ 1) : P.Active (C.beta (t • U)) :=
  (a.times (sts t)).congr fun _ => beta_smul u p m _

lemma active_axes {P : Plane C.Tang} (u : U.norm ≼ 1)
    (x : ∀ t, 0 ≤ C.beta U (P.base (t,0)) + C.beta U (P.base (-t,0)))
    (y : ∀ t, 0 ≤ C.beta U (P.base (0,t)) + C.beta U (P.base (0,-t))) :
    P.Active (C.beta U) :=
  (C.tilt_beta u).active_of_axes P x y (fun t => by
    rw [beta_shift u,beta_shift u,(C.tilt_beta u).zero]
    exact le_of_eq (by ring))

end Focus
end OAI.NumberTheory.RankCircuits.Velo
