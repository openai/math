/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rich.Stock
public import OAI.NumberTheory.RankCircuits.NSA.Saturation

public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Prices
public import OAI.NumberTheory.RankCircuits.Flags.GridCompact
public import OAI.NumberTheory.RankCircuits.Flags.Mesh

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  {V : C.Obj} {V' : HPrime → H.Obj} {a : w.Bundle V V'}
variable {d : Recipe} {q : Strip} {ε : ℝˢ}
variable {p : Play d q ε V} {z : G.R} {m K : ℝ}


open HX.Obj

namespace Recovery

def fit (X : V.Flag) (r : ℝ) (Z : V.Flag) :=
  (Z ⊔ X.shift (-(std r))) ⊓ X.shift (std r)


variable {r : ℝ} {X Y : V.Flag}

lemma fit_jog (hr : 0 ≤ r) (X Z : V.Flag) : Jog (fit X r Z) X r := by
  refine ⟨hr, Flag.Nudged.of_bracket ?_ (show fit X r Z ≤ X.shift (std r) from inf_le_right)⟩
  exact le_inf le_sup_right (Flag.shift_mono le_rfl (by xrtrop +cash))

lemma fit_self (h : Jog Y X r) : fit X r Y = Y := by
  rw [fit, sup_eq_left.mpr h.2.symm.shift_le, inf_eq_left.mpr h.2.le_shift]

lemma fit_nudge (h : Jog Y X r) {Z : V.Flag} {e : ℝˢ} (he : 0 ≤ e) (k : Z.Nudged Y e) :
    (fit X r Z).Nudged Y e :=
  (fit_self h) ▸ (k.sup ((Flag.Nudged.refl _).mono he)).inf ((Flag.Nudged.refl _).mono he)


/-- Any countable list of test flags on one mesh has lower envelope attained or
beaten, even for arbitrary legal price functions (not penalties). Indeed extend
to a probe-sized menu by interpolating stocking tokens. -/
lemma listed [C.Compact] (f : V.Flag → G.R) (l : Legal f)
    (s : Grain G) (Y : ℕ → V.Flag) (y : ∀ n, (Y n).On s) :
    ∃ Z, Z.On s ∧ ∀ n, f Z ≤ f (Y n) := by
  obtain ⟨r⟩ := Flag.stocked_on (fun _ : fixed Unit => V) (fun _ => s)
  choose t e using fun n => r.surj (std ()) ⟨Y n,y n⟩
  obtain ⟨g,eg⟩ := extend_seq t
  have lg : Legal r.get := by
    legal_intro I a ha b hb
    exact plot_iff_legal.mpr (r.rich _ _ ha.internal hb.internal).legal
  have x : Legal (fun i : HFin horizonN => f (r.get (std ()) (g (hval i))).val) := by legal
  obtain ⟨i,m⟩ := x.exists_min
  refine ⟨_,(r.get (std ()) (g (hval i))).prop,fun n => ?_⟩
  obtain ⟨j,h⟩ : ∃ j : HFin horizonN, hval j = std n := by
    have p := horizonN_gt n
    standardize with p
    exact ⟨⟨n,p⟩,rfl⟩
  specialize m j
  rw [h,eg,e] at m
  exact m

/-- Approximate dominance over countably many candidates, up to literal wiggle d. -/
lemma sturdy [C.Compact] (f : V.Flag → G.R) (X : V.Flag)
    (hr : 0 ≤ r) {d : ℝˢ} (hd : 0 < d) (md : G.Mod d) (nd : G.Mod d⁻¹)
    (lf : Legal f) (seq : ℕ → V.Flag) :
    ∃ Z, Jog Z X r ∧ ∀ n, let Y := seq n; Jog Y X r → ∃ W, W.Nudged Y d ∧ f Z ≤ f W := by
  obtain ⟨b,hb,mb,xb⟩ := X.fits_same.bound
  obtain ⟨s,hl,hu,h⟩ := Grain.exists_fine G (-(b+std r)) (b+std r) d
    (by xrtrop +cash) hd
  obtain ⟨Z,-,min⟩ := listed (fun Y => f (fit X r Y)) (by unfold fit; legal)
    s (fun n => (seq n).round s.ends) (fun _ => Flag.round_on ..)
  refine ⟨_,fit_jog hr X Z,?_⟩
  intro n Y y
  have yb : Y.Within s.lo s.hi := by
    rw [hl,hu]
    exact y.2.box xb
  have k := yb.round_bounds s.ends h md
  exact ⟨_, fit_nudge y hd.le (Flag.Nudged.of_bracket k.1 k.2),
    min n⟩

lemma mesh (g : ⊥ < G) (x y : G.R) :
    ∃ d : ℝˢ, 0 < d ∧ G.Mod d ∧ G.Mod d⁻¹ ∧ G.res d ≺ 1 ∧
      x * G.res d ≺ 1 ∧ y * G.res d ≺ 1 := by
  let u := (G.res G.v * (1 + |x| + |y|))⁻¹
  have big : 1 ≺ G.res G.v ∧ 0 < G.res G.v := by rtrop
  have h : 0 < u ∧ u ≺ 1 ∧ x*u ≺ 1 ∧ y*u ≺ 1 := by
    trop +zetaDelta
  refine ⟨u.val, by rtrop, u.mod, ?_, ?_⟩
  · rtrop
  rw [Scale.res_val]
  exact h.2

lemma nudge_d {d : ℝˢ} (md : G.Mod d) (h : X.Nudged Y d) : X.nd Y ≼ G.res d := by
  trop only [h.nd₁ md,h.nd_sq md]

lemma square {W : V.Flag} {d : ℝˢ} (md : G.Mod d) (tiny : G.res d ≺ 1)
    (h : W.Nudged Y d) (y : Jog Y X r) (U : V.Flag) (k : X.nd U * G.res d ≺ 1) :
    W.nd U ^ 2 =ₐ[2] Y.nd U ^ 2 := by
  have eq : W.nd U - Y.nd U ≼ G.res d := by
    trop only [W.unitPt.abs_d_sub Y.unitPt U.unitPt,nudge_d md h]
  trop +ring only [tiny,eq,k,y.span,nd_triangle Y X U,
    (W.nd U - Y.nd U) * (W.nd U + Y.nd U)]

variable [C.Compact] [w.Graded]


lemma fee_mesh {d : ℝˢ} (md : G.Mod d) (h : X.Nudged Y d)
    (k : slope V ε * t.fast.rate * V.dim * G.res d ≺ 1) :
    fee a ε X =ₐ[2] fee a ε Y := by
  rw [Floor.fee_eq, Floor.fee_eq]
  trop +ring only [a.dg_lip X Y, h.d₁ md, k, X.d₁_nonneg Y, (a.dg X - a.dg Y) * slope V ε]

lemma best (a : w.Bundle V V') (hr : 0 ≤ r) (X P U : V.Flag)
    (base : G.R) (bound : ℝ) (m : ℝ) (ε : ℝˢ) (seq : ℕ → V.Flag) :
    ∃ Z, Jog Z X r ∧ ∀ n, let Y := seq n; Jog Y X r →
      max (Z.nd P) (cost a ε m Z U - base - G.ofReal bound) ≤ₐ[2]
        max (Y.nd P) (cost a ε m Y U - base - G.ofReal bound) := by
  let obj (Z : V.Flag) := max (Z.nd P) (cost a ε m Z U - base - G.ofReal bound)
  have l : Legal obj := by
    unfold obj cost fee
    simp only [div_eq_mul_inv]
    have : Legal V' := a.legal_hot
    legal
  obtain ⟨d,hd,md,nd,tiny,fine,charge⟩ :=
    mesh (by trop [t.gaps]) (X.nd U) (slope V ε * t.fast.rate * V.dim)
  obtain ⟨Z,j,opt⟩ := sturdy obj X hr hd md nd l seq
  refine ⟨Z,j,?_⟩
  intro n Y y
  obtain ⟨W,h,le⟩ := opt n y
  change W.Nudged Y d at h
  apply AlmostLE.trans (.of_le le)
  have e := fee_mesh (a:=a) md h charge
  unfold obj cost
  have s := square md tiny h y U fine
  xtrop only [e,s,W.unitPt.abs_d_sub Y.unitPt P.unitPt,nudge_d md h,tiny]

lemma close {P U : V.Flag} {base : G.R} {bound : ℝ}
    (h : ∀ c : ℝ, 0 < c → ∃ Y, Jog Y X r ∧ Span Y P c ∧
      Capped (cost a ε m Y U - base) bound) :
    ∃ Y, Jog Y X r ∧ Y.nd P ≺ 1 ∧ Capped (cost a ε m Y U - base) bound := by
  obtain ⟨_,j,-⟩ := h 1 one_pos
  choose seq pick using fun n : ℕ => h (1 / (n+1)) (by positivity)
  obtain ⟨Z,z,opt⟩ := best a j.nn X P U base bound m ε seq
  have tiny : max (Z.nd P) (cost a ε m Z U - base - G.ofReal bound) ≺ 1 := by
    apply tiny_of_le_real
    intro c hc
    obtain ⟨n,e⟩ := exists_nat_one_div_lt (show 0 < c/2 by positivity)
    obtain ⟨y,d,k⟩ := pick n
    replace d := d.mono e.le
    have g : G.ofReal (c/2) < G.ofReal c := cast_lt _ _ _ |>.mpr (by linarith)
    rw [cast_div,cast_ofNat] at g
    rw [Span,Capped,EmbedStd.residue,cast_div,cast_ofNat] at d
    trop only [opt n y,d,k,g]
  refine ⟨Z,z,?_⟩
  trop only [tiny]

end Recovery
