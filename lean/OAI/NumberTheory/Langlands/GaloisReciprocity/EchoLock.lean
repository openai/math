module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.StationAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rhyme

/-!
# Pinning synchronized events after move
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet Blend Arith Filter
open scoped Ac

variable {L : ℝ} {f : Fixture L} {t : Terrain} {s : League f t} {v : Venue f}
  {D : s.campus.Kiosk} {m : Map v.B.R v.B.R} {b c : Broadcast v D.toDesk}
  {p : t.good} {x : (D.wheel p).Single}

set_option backward.isDefEq.respectTransparency.types false in
lemma Arrangement.token {h : Harmony m b c} (a : Arrangement h) (hx : D.IsEvent p x) :
    ∃ e : PPTerm a.σ.Local Mat.one, a.k.d.joint p e = a.left.w p x ∧
      ∀ X d, a.g.joint X 0 p 0 d e = h.left.joint p x X 0 0 d := by
  induction hx with
  | read i y =>
    refine ⟨.var (i,a.u.s y), ?_, fun X d => ?_⟩
    · rw [a.left.w_read,a.left_dec.s]
      simp only [Spell.joint, PPTerm.eval]
      rfl
    · simp only [Paint.joint,PPTerm.eval,Paint.pitched]
      rw [a.u_ink]
      rfl
  | bot =>
    refine ⟨.bot, ?_, fun X d => ?_⟩
    · simp only [Spell.joint,PPTerm.eval,RawPP.Hom.app_bot]
    · simp only [Paint.joint,PPTerm.eval,Recital.joint,RawPP.Hom.app_bot]
  | top =>
    refine ⟨.top, ?_, fun X d => ?_⟩
    · simp only [Spell.joint,PPTerm.eval,RawPP.Hom.app_top]
    · simp only [Paint.joint,PPTerm.eval,Recital.joint,RawPP.Hom.app_top]
  | inf _ _ ih jh =>
    obtain ⟨e,he,ke⟩ := ih
    obtain ⟨g,hg,kg⟩ := jh
    refine ⟨.inf e g, ?_, fun X d => ?_⟩
    · rw [RawPP.Hom.app_inf, ← he, ← hg]
      simp only [Spell.joint,PPTerm.eval]
    · simp only [Paint.joint,PPTerm.eval,Recital.joint,RawPP.Hom.app_inf]
      exact congrArg₂ (· ⊓ ·) (ke X d) (kg X d)
  | sup _ _ ih jh =>
    obtain ⟨e,he,ke⟩ := ih
    obtain ⟨g,hg,kg⟩ := jh
    refine ⟨.sup e g, ?_, fun X d => ?_⟩
    · rw [RawPP.Hom.app_sup, ← he, ← hg]
      simp only [Spell.joint,PPTerm.eval]
    · simp only [Paint.joint,PPTerm.eval,Recital.joint,RawPP.Hom.app_sup]
      exact congrArg₂ (· ⊔ ·) (ke X d) (kg X d)

variable [AgeReach v.B.P] [EvalRank]

lemma Harmony.echo (hs : s.OnAir) (hv : s.Member v) (hx : D.IsEvent p x)
    (sync : Campus.Syncs D p x) (h : Harmony m b c)
    (hb : b.Plays D) (hc : c.Plays D) (I : AgeCanvas t L) {r : ℝ}
    (lb : ∀ (X : t.Frame L) d, canvas X = I → 0 < d →
      let l := h.left.joint p x X 0 0 d
      let z := h.right.joint p x X 0 0 d
      r * (d * X.val.mass) ≤
        (v.B.P.place p).len l.obj - (v.B.P.place p).len (l ⊓ z).obj) :
    r ≤ 0 := by
  obtain ⟨a⟩ := h.arrange hs hv hb hc
  obtain ⟨e,he,ke⟩ := a.token hx
  obtain ⟨u,hu,ku⟩ := a.symm.token hx
  have hu' : a.k.d.joint p u = a.left.w p x :=
    hu.trans (sync _ _ _ (a.fusion hs.le) a.left_saves a.right_saves).symm
  have eq (X d) : a.g.joint X 0 p 0 d (e.inf u) =
      a.g.joint X 0 p 0 d e ⊓ a.g.joint X 0 p 0 d u := by
    simp only [Paint.joint,PPTerm.eval]
    rfl
  have ku' (X d) : a.g.joint X 0 p 0 d u = h.right.joint p x X 0 0 d := ku X d
  apply a.lit.reflect (p := p) (e := e.inf u) (e' := e) (B := I.frame 1) _ one_pos
  · simp only [Cast.film,Film.profile]
    rw [a.k.b.length _ _ _ _ _ zero_le_one, a.k.b.length _ _ _ _ _ zero_le_one]
    have : a.k.d.joint p (e.inf u) = a.k.d.joint p e := by
      refine Eq.trans (b := a.k.d.joint p e ⊓ a.k.d.joint p u) ?_ ?_
      · simp only [Spell.joint,PPTerm.eval]
      · rw [he, hu', inf_idem]
    rw [this]
  · intro k
    simp only [Film.profile,Film.mass,h.unit,one_mul]
    rw [eq,ke,ku',← sub_div]
    exact (le_div_iff₀ (mul_pos (mul_pos k.2 one_pos) (Box.mass_pos _))).mpr
      (lb ((I.frame 1).shrink k k.2) _ (show canvas (I.frame 1) = I from I.recover' 1) (mul_pos k.2 one_pos))
  · intro X d hd
    simp only [Film.profile,Film.mass,h.unit,one_mul]
    rw [eq,len_rk h.valid.places,len_rk h.valid.places]
    exact div_le_div_of_nonneg_right (rk_mono inf_le_left) (mul_pos hd X.val.mass_pos).le

open MeasureTheory

section
omit [EvalRank]
variable {R : Arith} {u : R.Place} {X : R.C} {F G : u.Eval → ℝ}

private lemma nice (h : Continuous F) : Integrable F u.law :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma vanishes (h : Continuous F) (nn : 0 ≤ F)
    (hi : (∫ e, F e ∂u.law) ≤ 0) (e : u.Eval) : F e = 0 :=
  by_contra fun ne =>
    hi.not_gt (integral_pos_of_integrable_nonneg_nonzero h (nice h) nn ne)

private lemma louder (hf : Continuous F) (hg : Continuous G)
    (l : u.IsLocal X) {y z : Sb X} {r : ℝ}
    (fy : ∀ e : u.Eval, e.len y.obj = F e * r) (gz : ∀ e : u.Eval, e.len z.obj = G e * r) :
    (∫ e, max (F e - G e) 0 ∂u.law) * r ≤ u.len y.obj - u.len (y ⊓ z).obj := by
  have mono (e : u.Eval) {a b : Sb X} (le : a ≤ b) : e.len a.obj ≤ e.len b.obj := by
    rw [e.len_exact (l.of_monic b.incl_monic)
      ⟨Sb.ofLE_monic le,(Sb.ofLE le).exact_range,Sb.proj_epic _⟩]
    exact le_add_of_nonneg_right (e.len_nonneg _)
  have slow (a : Sb X) := EvalBeat.len (l.of_monic a.incl_monic)
  have diff := (slow y).sub (slow (y ⊓ z))
  rw [← integral_mul_const, ← diff.avg]
  apply integral_mono ((nice ((hf.sub hg).max continuous_const)).mul_const r) diff.good
  intro e
  change max (F e - G e) 0 * r ≤ e.len y.obj - e.len (y ⊓ z).obj
  rcases max_choice (F e - G e) 0 with k | k
  · rw [k,sub_mul,← fy,← gz]
    exact sub_le_sub_left (mono e inf_le_right) _
  · rw [k,zero_mul]
    exact sub_nonneg.mpr (mono e inf_le_left)

end

namespace Harmonics

variable (k : Harmonics v t) (hs : s.OnAir) (hv : s.Member v) (hx : D.IsEvent p x)
    (sync : Campus.Syncs D p x) (hb : b.Plays D)
include hs hv sync hb

lemma le (hc : c.Plays D) (e) (I : AgeCanvas t L) :
    ((k.move b).drum hx).profile e I ≤ ((k.move c).drum hx).profile e I := by
  let F := fun e => ((k.move b).drum hx).profile e I
  let G := fun e => ((k.move c).drum hx).profile e I
  have f : Continuous F := Drum.continuous_profile _ _
  have g : Continuous G := Drum.continuous_profile _ _
  apply sub_nonpos.mp
  apply le_trans (le_max_left _ 0)
  apply le_of_eq
  refine vanishes ((f.sub g).max continuous_const) (fun _ => le_max_right ..) ?_ e
  obtain ⟨h⟩ := k.harmony b c (s.spokes D) (s.spokes D)
  apply h.echo hs hv hx sync hb hc I
  intro X d hX hd l z
  apply louder f g ((v.B.P.place p).isLocal_reduce ..)
  · intro a
    refine (k.eval h p x a X 0 d).trans (((k.move b).drum hx).value a X 0 hd.le |>.trans ?_)
    rw [sub_zero,hX]
  · intro a
    refine (k.eval h.symm p x a X 0 d).trans (((k.move c).drum hx).value a X 0 hd.le |>.trans ?_)
    rw [sub_zero,hX]

lemma same (hc : c.Plays D) (e) (I) :
    ((k.move b).drum hx).profile e I = ((k.move c).drum hx).profile e I :=
  le_antisymm (k.le hs hv hx sync hb hc e I) (k.le hs hv hx sync hc hb e I)

lemma still (e) (I J) :
    ((k.move b).drum hx).profile e I = ((k.move b).drum hx).profile e J := by
  apply Drum.constant
  intro A d
  let X := A.frame 1
  have hX : canvas X = A := A.recover' _
  have hY : canvas (sunset d X) = A.shift d :=
    congrArg (·.shift d) hX
  obtain ⟨b',w,tr⟩ := k.shift b d
  rw [k.same hs hv hx sync hb (Broadcast.Widens.plays w hb) e A]
  have hm : Real.exp d * (sunset d X).val.mass = X.val.mass := by
    change Real.exp d * ((Lens.travel d).box X.val).mass = _
    rw [Lens.mass]
    change _ * (Real.exp (-d) * _) = _
    rw [← mul_assoc, ← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  apply mul_right_cancel₀ X.val.mass_pos.ne'
  let B := ((k.move b).drum hx).value e (sunset d X) 0 zero_le_one
  let C := ((k.move b').drum hx).value e X 0 zero_le_one
  rw [sub_zero,one_mul,hY] at B
  rw [sub_zero,one_mul,hX] at C
  rw [← C]
  refine Eq.trans ?_ (tr p x e X 0 1).symm
  erw [B]
  rw [mul_left_comm (Real.exp d), hm]

lemma binary (I : AgeCanvas t L) (e) :
    ((k.move b).drum hx).profile e I = 0 ∨ ((k.move b).drum hx).profile e I = 1 := by
  let a := k.move b
  have ha : a.Plays D := Broadcast.Widens.plays (k.widens _) hb
  let u := v.B.P.place p
  let F := fun e => (a.drum hx).profile e I
  have f : Continuous F := Drum.continuous_profile _ _
  have hf := a.black_local hx F f (fun e X => k.still hs hv hx sync hb e X I)
  obtain ⟨h⟩ := k.harmony a a (s.spokes D) (s.spokes D)
  have z : F e - F e * F e = 0 := by
    apply vanishes (f.sub (f.mul f))
    · intro y
      have h0 : 0 ≤ F y := Drum.profile_nonneg ..
      have h1 : F y ≤ 1 := (Drum.profile_le ..).trans_eq a.unit
      exact sub_nonneg.mpr (mul_le_of_le_one_right h0 h1)
    · apply h.echo hs hv hx sync ha ha I
      intro X d _ hd l r
      have meet : u.len (l ⊓ r).obj = (∫ e, F e * F e ∂u.law) * (d * X.val.mass) := by
        simpa only [sub_zero] using h.side.wheel p x x hf hf (a.black_flat hx) X hd.le
      have left : u.len l.obj = u.len (Ear a.showAt p x X 0 0 d) :=
        (h.kept_left.laws.length p x X 0 hd.le).trans
          ((a.laws.length p x X 0 hd.le).trans (by rw [h.unit,a.unit])).symm
      have left' : u.len l.obj = (∫ e, F e ∂u.law) * (d * X.val.mass) := by
        rw [left, ← (EvalBeat.len (ear_local ..)).avg, ← integral_mul_const]
        apply integral_congr_ae
        exact .of_forall fun e => (hf.eval e X 0 hd.le).trans (by rw [sub_zero,a.unit,one_mul])
      change (∫ e, F e - F e * F e ∂u.law) * _ ≤ u.len l.obj - u.len (l ⊓ r).obj
      rw [left',meet,integral_sub (nice f) (show Integrable (fun e => F e * F e) u.law from nice (f.mul f)),sub_mul]
  have : F e * (1 - F e) = 0 := by rw [mul_sub,mul_one,z]
  exact (mul_eq_zero.mp this).imp_right fun h => (sub_eq_zero.mp h).symm

omit sync in
lemma pins : Campus.Pins D (k.move b).showAt := by
  intro p x hx sync e
  by_cases h : Nonempty (AgeCanvas t L)
  · let I := h.some
    refine ⟨_, k.binary hs hv hx sync hb I e, ?_⟩
    intro X w l d hl
    rw [(k.move b).unit,one_mul,k.still hs hv hx sync hb e I (canvas X)]
    exact ((k.move b).drum hx).value e X w hl
  · exact ⟨0, .inl rfl, fun X => (h ⟨canvas X⟩).elim⟩

end Harmonics

omit [AgeReach v.B.P] in
theorem League.OnAir.theater [HarmonicsAPI] (hs : s.OnAir)
    (reach : ∀ w : Venue f, AgeReach w.B.P) : s.campus.Theater L := by
  intro J
  obtain ⟨w, hw, d, hd⟩ := Broadcast.exists_plays J
  obtain ⟨k⟩ := HarmonicsAPI.exists_harmonics w _ hs.wide
  have := reach w
  let a := k.move d
  exact ⟨w.B, a.T, a.showAt, inferInstance, a.valid, a.unit, a.laws, k.pins hs hw hd⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
