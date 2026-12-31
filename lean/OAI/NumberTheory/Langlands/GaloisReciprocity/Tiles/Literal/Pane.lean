module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Heat
import OAI.NumberTheory.Langlands.FinLaw.Entropy
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag

/-!
# Real exposures at a positive pane pair
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal

open ArithmeticGeometry.Langlands

open Real

variable {M : Mission}

/-- One setting: box, sheet, world and bands. -/
structure Venue (k : ℝ) (L : Stage M) (P : ℝ)
    (B : Pack.Box ℝ) (prec : ℝ) (S : Sheet M) (b c : Band) : Prop where
  valid : L.Valid P
  works : L.toMill.Works
  covers : prec ≤ P
  sheet : S.Valid k B prec
  left : b.Good
  right : c.Good

/-- One active pair of panes. -/
structure Focus (k : ℝ) (L : Stage M) (P : ℝ)
    (B : Pack.Box ℝ) (prec : ℝ) (S : Sheet M)
    (b c : Band) (p : Nat.Primes) (j : ℕ)
    (i : L.pane .low b) (l : L.pane .high c) : Prop
    extends Venue k L P B prec S b c where
  hp : M.good p
  hj : 0 < j
  area : 0 < Shot.area ⟨p,j,.low⟩ ((L.pix .low b).shape i) ((L.pix .high c).shape l)

variable {k : ℝ} {L : Stage M} {P : ℝ}
  {B : Pack.Box ℝ} {prec : ℝ} {S : Sheet M}
  {b c : Band} {p : Nat.Primes} {j : ℕ}
  {i : L.pane .low b} {l : L.pane .high c}
  {A V : Alphabet} {d : ℕ}

namespace Focus

variable (h : Focus k L P B prec S b c p j i l)

include h

private lemma left_bound (x : Bool) (r : Fin M.r) :
    |way L d .low b x i r| ≤ exp (M.load d b) := by
  cases x
  · change |(0:ℝ)| ≤ _; rw [abs_zero]; positivity
  · exact h.valid.dir_le _ _ h.left i r

private lemma right_bound (x : Bool) (r : Fin M.r) :
    |way L d .high c x l r| ≤ exp (M.load d c) := by
  cases x
  · change |(0:ℝ)| ≤ _; rw [abs_zero]; positivity
  · exact h.valid.dir_le _ _ h.right l r

private lemma product (x y : Bool) :
    |way L d .high c y l ⬝ᵥ way L d .low b x i -
      (if x && y then M.value d p j else 0)| ≤
        exp (M.load d b + M.load d c - prec) := by
  cases x <;> cases y
  · simp [way, (exp_pos _).le]
  · simp [way, (exp_pos _).le]
  · simp [way, (exp_pos _).le]
  · exact (h.valid.dir_dot h.works d h.hp h.hj h.left h.right h.area).trans
      (exp_le_exp.mpr (sub_le_sub le_rfl h.covers))

variable {J z : ℝ}

private lemma shear (budget : B.err + M.load d b + M.load d c ≤ J) (x y : Bool) :
    ∃ E : ℝ, 0 ≤ E ∧ B.err ≤ J ∧ 2*(J+E) ≤ k*J ∧
      Tile.ShearTests S.tile B prec E (way L d .high c y l) (way L d .low b x i)
        (if x && y then M.value d p j else 0) := by
  have hx := h.sheet.box.slack
  have hl := M.one_le_load d b
  have hr := M.one_le_load d c
  obtain ⟨C,hC,le,g⟩ := h.sheet.exposure
  have nn : 0 ≤ J := by linarith
  refine ⟨C*J, mul_nonneg hC nn, by linarith, ?_, g.shear (by linarith) ?_ ?_ ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right le nn]
  · exact fun r => (h.right_bound y r).trans (exp_le_exp.mpr (by linarith))
  · exact fun r => (h.left_bound x r).trans (exp_le_exp.mpr (by linarith))
  · exact (h.product x y).trans (exp_le_exp.mpr (by linarith))

private lemma probe [Fintype V]
    {u : V → ℝ} (hz : 0 ≤ z) (budget : Probe M d B b c u z J) (y : Bool) :
    ∃ E : ℝ, 0 ≤ E ∧ z ≤ J ∧ B.err ≤ J ∧ 2*(J+E) ≤ k*J ∧
      Tile.ProbeTests S.tile B prec E (way L d .high c y l) (L.dir .low b d i)
        (if y then M.value d p j else 0) u := by
  have hx := h.sheet.box.slack
  have hl := M.one_le_load d b
  have hr := M.one_le_load d c
  obtain ⟨C,hC,le,g⟩ := h.sheet.exposure
  obtain ⟨t,hu,hb,hb'⟩ : ∃ t, (∀ v, |u v| ≤ exp t) ∧
      M.load d b + t + M.load d c ≤ J ∧ B.err + M.load d c + z ≤ J := by
    rcases budget with ⟨hu,hb⟩|⟨hu,hb⟩
    · exact ⟨0,by simpa,by linarith,by linarith⟩
    · exact ⟨_,hu,by linarith,hb⟩

  have nn : 0 ≤ J := by linarith
  refine ⟨C*J,mul_nonneg hC nn,by linarith,by linarith,?_,g.probe (by linarith) ?_ ?_ ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right le nn]
  · exact fun r => (h.right_bound y r).trans (exp_le_exp.mpr (by linarith))
  · intro r v
    rw [abs_mul]
    refine (mul_le_mul (h.valid.dir_le _ d h.left i r) (hu v) (abs_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]; linarith
  · intro v
    rw [abs_mul]
    refine (mul_le_mul (h.product true y) (hu v) (abs_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]; linarith

end Focus

/-- Read a word from the drum. -/
def word (S : Sheet M) (V : Alphabet) : Port S.Word (S.Body V) :=
  (turn S.word).trans (.left ..)

/-- Read a word with the bonus letter. -/
def letters (S : Sheet M) (V : Alphabet) : Port (S.Word.prod V) (S.Body V) :=
  turn (S.word.prodCongr (Equiv.refl _))

/-- Predicting the high letter from a positive tag. -/
private lemma toward [EN.PredictionResults] (a : Setup S V A) (hc : L.C.Valid)
    (ha : 0 ≤ a.amp) {X : Alphabet} (lo : Port X (S.Body V)) (hi : Port S.H (S.Body V))
    {e J : ℝ} (le : 2 * e ≤ k*J) (g : Tile.Predicted (FinLaw.unif _) hi.get lo.get e) :
    a.D.level S.H - a.amp^2 * k * J ≤ pairing (a.D.tag L.C lo) (a.D.tag L.C hi) := by
  have pred : Tile.Predicted (FinLaw.unif _) (hi.trans a.mount).get (lo.trans a.mount).get e :=
    predict_pre a.mount g
  refine le_trans ?_ (pair_predict hc ha pred)
  change a.amp^2 * log (Nat.card S.H) - _ ≤ a.amp ^ 2 * _
  linarith only [mul_le_mul_of_nonneg_left le (sq_nonneg a.amp)]

section Test

variable [Tile.ExposureAPI]
  (h : Focus k L P B prec S b c p 1 i l) {J : ℝ}

private lemma choose_cost {D : Set ℝ} {t z : ℝ}
    (valid : B.Valid) (small : B.Small prec z t D) (err : B.err ≤ J) (le : z ≤ J)
    (live : Bool) :
    ∃ z' ≤ J, B.Small prec z' (if live then t else 0) D := by
  cases live
  · exact ⟨_,err,Tile.ExposureAPI.zero valid ..⟩
  · exact ⟨_,le,small⟩

include h

private lemma small_shear (test : Test M d B prec b c p J) (x y : Bool) :
    ∃ z E : ℝ, 2*(z+E) ≤ k*J ∧
      Tile.ShearTests S.tile B prec E (way L d .high c y l) (way L d .low b x i)
        (if x && y then M.value d p 1 else 0) ∧
      B.Small prec z (if x && y then M.value d p 1 else 0) B.carrier := by
  obtain ⟨-,z,hz,g,small⟩ := test
  obtain ⟨E,-,err,le,T⟩ := h.shear (d := d) (by linarith) x y
  have le_z : z ≤ J := by linarith [h.sheet.box.slack,M.one_le_load d b,M.one_le_load d c]
  obtain ⟨z',le',small'⟩ := choose_cost h.sheet.box small err le_z (x && y)
  exact ⟨z',E,by linarith,T,small'⟩

variable [EN.PredictionResults]

lemma Focus.edge (test : Test M d B prec b c p J) (a : Setup S V A) (ha : 0 ≤ a.amp)
    (x y : Bool) :
    (a.high L d c y).level - a.amp^2 * k * J ≤
      pairing ((a.low L d b x).tag L.C i) ((a.high L d c y).tag L.C l) := by
  obtain ⟨z,E,le,T,small⟩ := small_shear h test x y
  unfold Stroke.tag Stroke.level
  refine toward a h.valid.climate ha ((a.low L d b x).read i) ((a.high L d c y).read l) le ?_
  have tmp := predict_pre (word S V) (T.predict small)
  exact tmp

lemma Focus.probe_edge {u : V → ℝ} (test : ProbeTest M d B prec b c u p J)
    (a : Setup S V A) (ha : 0 ≤ a.amp) (y : Bool) :
    (a.high L d c y).level - a.amp^2 * k * J ≤
      pairing ((a.probe L d b u).tag L.C i) ((a.high L d c y).tag L.C l) := by
  let := Fintype.ofFinite V
  obtain ⟨-,D,hu,z,hz,cost,small⟩ := test
  obtain ⟨E,-,le_z,err,le,T⟩ := h.probe hz cost y
  obtain ⟨z',le',small'⟩ := choose_cost h.sheet.box small err le_z y
  have bound : 2*(z'+E) ≤ k*J := by linarith
  unfold Stroke.tag Stroke.level
  refine toward a h.valid.climate ha ((a.probe L d b u).read i) ((a.high L d c y).read l) bound ?_
  have tmp := predict_pre (letters S V) (T.predict hu small')
  exact tmp

end Test

section Slant

private lemma tag_full (S : Sheet M) (V : Alphabet) (amp : ℝ)
    (L : Stage M) (hc : L.C.Valid) (d : ℕ) (b : Band)
    (x : Axis M) (i : L.pane .low b) :
    let a := S.straight V amp
    ∃ (U : Alphabet) (r : Port U (S.Body V)) (f : U → S.K),
      ((a.lowTex L d).tag L.C b x i = L.C.tag r amp) ∧
      ∀ w, f (r.get w) = ((a.low L d b x.isSome).read i).get w := by
  classical
  intro a
  let p := (a.low L d b x.isSome).read i
  unfold Texture.tag
  by_cases e : (a.lowTex L d).Plus x
  · have g : p.Apart (.right ..) := (Port.apart _ _).pre_left _
    refine ⟨_,g.pair,Prod.fst,?_,fun _ => rfl⟩
    rw [ite_eq_left e]
    exact (hc.tag_joint g amp).symm
  · exact ⟨_,p,id,by rw [ite_eq_right e,add_zero]; rfl,fun _ => rfl⟩

variable [Tile.ExposureAPI] [EN.PredictionResults]

lemma Focus.slant (h : Focus k L P B prec S b c p 1 i l) {J : ℝ}
    (test : Test M d B prec b c p J)
    [AddCommGroup V] (t : Port (S.Body V) ((S.Body V).prod (S.Body V)))
    (shear : @Sheared _ (S.group V) t)
    (x y : Axis M) {amp : ℝ} (ha : 0 ≤ amp) :
    let a := S.straight V amp;
    -(amp^2 * k * J) ≤ pairing
      (L.S.run (.left ..) ((a.lowTex L d).tag L.C b x i + a.D.cold L.C))
      (L.S.run t ((a.highTex L d).tag L.C c y l)) := by
  intro a
  let q : Port S.H (S.Body V) := (a.high L d c y.isSome).read l
  obtain ⟨z,E,le,T,small⟩ := small_shear h test x.isSome y.isSome
  obtain ⟨U,r,f,hear,eq⟩ := tag_full S V amp L h.valid.climate d b x i
  have cool : a.D.cold L.C = L.C.thermal (S.Body V) (-amp) := L.C.tag_refl _
  have high : (a.highTex L d).tag L.C c y l = L.C.tag q amp := by
    unfold Texture.tag; rw [ite_eq_right (fun h => by cases h.1), add_zero]
    rfl
  rw [hear,cool,high,← Climate.tag_trans]
  refine le_trans ?_ (spare_predict h.valid.climate ha (e := z+E) ?_)
  · linarith only [mul_le_mul_of_nonneg_left le (sq_nonneg amp)]
  let read : S.Body V → Tile.Word M.r S.c S.f := (word S V).get

  obtain ⟨neg,e⟩ : ∃ neg : Bool, (q.trans t).get = fun w =>
      S.tile.high (way L d .high c y.isSome l)
        (if neg then read w.2 - read w.1 else read w.1 + read w.2) := by
    rcases shear with s|s
    · exact ⟨true,by funext w; rw [Port.get_trans,s]; rfl⟩
    · exact ⟨false,by funext w; rw [Port.get_trans,s]; rfl⟩
  rw [e]
  have tmp := predict_pre ((word S V).prod (word S V)) (T.predict_pair small neg)
  exact predict_via tmp (fun w => (f w.1, read w.2)) (fun w => Prod.ext (eq w.1) rfl)

end Slant

section Bill

variable [EN.InformationBoundResults]

/-- Thinness at extra log cost bounded by a budget. -/
def Invoice (B : Pack.Box ℝ) (prec value : ℝ) (D : Set ℝ) (amp budget : ℝ) : Prop :=
  ∃ z : ℝ, 0 ≤ z ∧ B.Thin prec z value D ∧ amp^2 * z ≤ budget

private lemma invoice {Ω : Alphabet} {X : Alphabet} (r : Port Ω (S.Body V))
    (x : Ω → X) (y : Ω → S.H)
    {D : Set ℝ} {value e J : ℝ}
    (thin : B.Thin prec ((FinLaw.unif Ω).condEntropy y x + e) value D)
    (nn : 0 ≤ e) (le : e ≤ k * J)
    (a : Setup S V A) (hc : L.C.Valid) (ha : 0 ≤ a.amp)
    (lo : Port X (S.Body V)) (hi : Port S.H (S.Body V))
    (hx : lo.get = fun b => x (r.get b)) (hy : hi.get = fun b => y (r.get b)) :
    Invoice B prec value D a.amp (a.D.level S.H -
      pairing (a.D.tag L.C lo) (a.D.tag L.C hi) + a.amp^2 * k * J) := by
  refine ⟨_,add_nonneg (FinLaw.condEntropy_nonneg ..) nn, thin, ?_⟩
  have h := pair_upper hc (lo.trans a.mount) (hi.trans a.mount) ha
  have step := cond_pre a.mount lo.get hi.get
  change (FinLaw.unif A).condEntropy (hi.trans a.mount).get (lo.trans a.mount).get = _ at step
  rw [step,hx,hy,cond_pre] at h

  change pairing (a.D.tag L.C lo) (a.D.tag L.C hi) ≤ _ at h
  change _ ≤ a.amp ^ 2 * log (Nat.card S.H) - _ + _
  linarith only [h,mul_le_mul_of_nonneg_left le (sq_nonneg a.amp)]

lemma Focus.bill (h : Focus k L P B prec S b c p j i l) {J : ℝ}
    (cost : B.err + M.load d b + M.load d c ≤ J) (a : Setup S V A) (ha : 0 ≤ a.amp) :
    Invoice B prec (M.value d p j) B.carrier a.amp
      ((a.high L d c true).level - pairing ((a.low L d b true).tag L.C i)
        ((a.high L d c true).tag L.C l) + a.amp^2 * k * J) := by
  obtain ⟨E,nn,err,le,T⟩ := h.shear cost true true
  have bound : E ≤ k*J := by linarith [h.sheet.box.slack]
  exact invoice (X := S.K) (word S V) _ _ T.thin nn bound a h.valid.climate ha
    ((a.low L d b true).read i) ((a.high L d c true).read l) rfl rfl

lemma Focus.record (h : Focus k L P B prec S b c p j i l)
    {u : V → ℝ} {D : Set ℝ} {J : ℝ}
    (r : Record M d B b c u D J) (a : Setup S V A) (ha : 0 ≤ a.amp) :
    Invoice B prec (M.value d p j) D a.amp
      ((a.high L d c true).level - pairing ((a.probe L d b u).tag L.C i)
        ((a.high L d c true).tag L.C l) + a.amp^2 * k * J) := by
  let := Fintype.ofFinite V
  obtain ⟨z,hz,cost,t,cover,card⟩ := r.size
  rw [Nat.card_eq_fintype_card] at card
  obtain ⟨E,nn,le_z,err,le,T⟩ := h.probe hz cost true
  have bound : z+E ≤ k*J := by linarith
  have thin := T.thin r.inj r.mem t cover card
  rw [add_assoc] at thin
  exact invoice (X := S.Word) (letters S V) _ _ thin (add_nonneg hz nn) bound a
    h.valid.climate ha ((a.probe L d b u).read i) ((a.high L d c true).read l) rfl rfl

end Bill

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal
