module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Heat
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Tools
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.FinLaw.Entropy

/-!
# Raw and literal readings: thermal comparisons

The deep synthesis in raw grids will be used with elementary static
tags, at small squared error, to buy literal readings.

No passive alphabets needed beyond those for raw synthesis: in the
high direction we *remove* a coarse digit from the hot raw row by
a complement transfer via exposure.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal

open ArithmeticGeometry.Langlands

open Real

section Extra

lemma predict_extra {X Y Z A : Type} [Sub Y] [AddCommGroup Z] {law : FinLaw A}
    {x : A → X} {y : A → Y} {e : ℝ} (h : Tile.Predicted law y x e)
    (r : X → Z) {z : A → Z} (eq : ∀ a, r (x a) = z a) :
    Tile.Predicted law (fun a => (y a,z a)) x e := by
  obtain ⟨f,h⟩ := h
  refine ⟨fun x => (f x,r x), ?_⟩
  simp only [eq, Prod.mk_sub_mk, sub_self]
  exact (law.entropy_comp_le _ (fun t => (t,(0 : Z)))).trans h

variable {R : Static} {c : Climate R}
  {X Y W A B : Alphabet}

lemma tag_hot_eq (h : c.Valid) {u : ℝ} (hu : 0 ≤ u) (p q : Port X A)
    (eq : ∀ a, p.get a = q.get a) :
    c.tag p u = c.tag q u := h.tag_eq_hot hu (fun x y => by rw [eq x, eq y])

lemma split_right (h : c.Valid) (p : Port (X.prod Y) A) (u : ℝ) :
    c.tag p u + c.tag ((Port.left _ _).trans p) (-u) =
      c.tag ((Port.right _ _).trans p) u := by
  have a := ((Port.apart X Y).post p).symm
  let t : Port (Y.prod X) (X.prod Y) := turn (Equiv.prodComm ..)
  have e : a.pair = t.trans p := by ext; simp [t, turn]; rfl
  rw [h.tag_cancel_joint a, e, Climate.tag_trans _ t, turn_tag h]
  rfl

lemma tag_turn (h : c.Valid) (e : X ≃ Y) (p : Port X A) (u : ℝ) :
    c.tag ((turn (Y := Y) e).trans p) u = c.tag p u := by
  rw [Climate.tag_trans,turn_tag h]; rfl

lemma dist2_add (x y z w : R.Flag A) :
    dist (x+y) (z+w)^2 ≤ 2 * (dist x z ^ 2 + dist y w ^ 2) := by
  rw [← Score2.coneAdd_eq, ← Score2.coneAdd_eq]
  apply le_trans (pow_le_pow_left₀ dist_nonneg (dist_coneAdd_le ..) _)
  linarith [sq_nonneg (dist x z - dist y w)]

lemma dist2_translate (x y z : R.Flag A) :
    dist (x+z) (y+z)^2 ≤ dist x y ^ 2 := by
  rw [← Score2.coneAdd_eq, ← Score2.coneAdd_eq]
  simpa using pow_le_pow_left₀ dist_nonneg (dist_coneAdd_le x z y z) 2

end Extra

variable {M : Mission} {S : Sheet M} {V A : Alphabet}
  {R : Static} {c : Climate R}

section Probe

def rawProbe (S : Sheet M) (v : Fin M.r → ℝ) (u : V → ℝ) :
    S.Z.prod (V.prod S.grid) ≃ V.prod (S.grid.prod S.Z) where
  toFun x := (x.2.1, (x.2.2 : Fin M.r → ZMod S.n) - col S.n v (u x.2.1), x.1)
  invFun y := (y.2.2,y.1,(y.2.1 : Fin M.r → ZMod S.n) + col S.n v (u y.1))
  left_inv _ := Prod.ext rfl (Prod.ext rfl (sub_add_cancel ..))
  right_inv _ := Prod.ext rfl (Prod.ext (add_sub_cancel_right ..) rfl)

lemma probed_raw [EN.PredictionResults] {D : ℝ} (raw : Tile.RawTests M.r S.c S.f D)
    (h : c.Valid) (a : Setup S V A) (ha : 0 ≤ a.amp) (v : Fin M.r → ℝ) (u : V → ℝ) :
    dist (c.tag ((S.probe u v).trans a.mount) a.amp + c.tag a.mount (-a.amp))
      (c.tag ((Stage.hide V S.n v u).trans a.input) (-a.amp)) ^ 2 ≤
      4 * (a.amp^2 * D) := by
  let p := (S.probe u v).trans a.mount
  let g := (S.packV V).trans (rawProbe S v u)
  let j := (turn (Y := V.prod (S.grid.prod S.Z)) g).trans a.mount
  let q := (Port.right ..).trans j
  have eq : (Stage.hide V S.n v u).trans a.input = (Port.left ..).trans j := rfl
  let : AddCommGroup S.grid := inferInstanceAs (AddCommGroup (Fin M.r → ZMod S.n))
  let : AddCommGroup S.Z := inferInstanceAs (AddCommGroup (Tile.Cell S.c S.f))
  let : AddCommGroup (S.grid.prod S.Z) := inferInstanceAs (AddCommGroup (S.grid × S.Z))
  let x (z : A) := (S.word (a.mount.get z).1).2
  let y (z : A) (i : Fin M.r) := Tile.Cell.floor S.c S.f (v i * u (a.mount.get z).2)
  have hxy : (fun z i => Tile.Cell.raw (x z i) - Tile.Cell.raw (y z i)) =
      fun z => (q.get z).1 := by
    ext z i
    rw [show y z i = Tile.Cell.floor .. from rfl, Tile.Cell.raw_floor]
    change _ = Tile.Cell.raw (x z i) - col S.n v (u (a.mount.get z).2) i
    rw [Digit.floor, col, S.cast_n]
  have b := raw.shift (FinLaw.unif A) x y
  rw [hxy] at b
  have b' := predict_via b (z := p.get) Prod.snd (fun _ => rfl)
  have fin := predict_extra b' (z := fun z => (q.get z).2) Prod.fst (fun _ => rfl)
  rw [eq, ← split_left h j, neg_neg, tag_turn h g,
    add_comm (c.tag a.mount _)]
  refine (dist2_translate ..).trans (dist_predict h (p := p) (q := q) ha fin ?_)
  rw [Sheet.Word, card_prod, card_prod S.grid S.Z, Nat.card_congr S.rawY, mul_comm]

end Probe

section Low

namespace Sheet

variable (S)

abbrev letter := Stage.letter S.n

def lowRaw : S.Core ≃ S.letter.prod S.grid :=
  S.word.trans Tile.rawTier

def rawSlide (v : Fin M.r → ℝ) : Equiv.Perm (S.letter.prod S.grid) where
  toFun x := (x.1,(x.2 : Fin M.r → ZMod S.n) - col S.n v (Stage.fraction S.n x.1))
  invFun x := (x.1,(x.2 : Fin M.r → ZMod S.n) + col S.n v (Stage.fraction S.n x.1))
  left_inv _ := Prod.ext rfl (sub_add_cancel ..)
  right_inv _ := Prod.ext rfl (add_sub_cancel_right ..)

lemma slide_get (v : Fin M.r → ℝ) (x : S.letter.prod S.grid) :
    (S.rawSlide v x).2 = Tile.lowTier v x := by
  ext i
  change _ = x.2 i - Digit.floor _ (v i * Digit.toReal x.1)
  change x.2 i - col S.n v (Stage.fraction S.n x.1) i = _
  rw [Digit.floor, Digit.toReal, col, Stage.fraction, S.cast_n]

def rawLow (v : Fin M.r → ℝ) : Port S.letter S.Core :=
  (Stage.hide S.letter S.n v (Stage.fraction S.n)).trans (turn S.lowRaw)

def ridge : Port S.H S.Core := (Port.left ..).trans (S.low 0)

end Sheet


/-- Low: add core to negative raw column; add hot top of static z. -/
lemma contrast_low [EN.PredictionResults] {D : ℝ} (raw : Tile.RawTests M.r S.c S.f D)
    (h : c.Valid) (p : Port S.Core A) {u : ℝ} (hu : 0 ≤ u)
    {v : Fin M.r → ℝ} {J : ℝ} (hJ : 1 ≤ J) (hv : ∀ i, |v i| ≤ exp J) :
    dist (c.tag ((S.low v).trans p) u)
      (c.tag p u + c.tag ((S.rawLow v).trans p) (-u) + c.tag (S.ridge.trans p) u) ^ 2 ≤
      4 * (u^2 * (D * J)) := by
  let w := (turn (Y := S.Word) S.word).trans p
  let src := (S.low v).trans p
  let x := (Port.right ..).trans src
  let g := S.lowRaw.trans (S.rawSlide v)
  let joint := (turn (Y := S.letter.prod S.grid) g).trans p
  let y := (Port.right ..).trans joint
  let : AddCommGroup S.grid := inferInstanceAs (AddCommGroup (Fin M.r → ZMod S.n))
  have e₁ : c.tag src u = c.tag x u + c.tag (S.ridge.trans p) u := by
    rw [split_tag h src, add_comm]
    exact congrArg (_+·) (tag_hot_eq h hu _ _ fun _ => rfl)
  have e₂ : c.tag p u + c.tag ((S.rawLow v).trans p) (-u) = c.tag y u := by
    have := split_right h joint u
    rw [tag_turn h g] at this
    exact this
  rw [e₁,e₂]
  apply (dist2_translate ..).trans
  refine dist_predict h hu ?_ (Nat.card_congr S.rawY)
  have test := predict_pre w (raw.low hJ hv)
  have : y.get = fun z => Tile.lowTier v (Tile.rawTier (w.get z)) :=
    funext fun _ => S.slide_get ..
  rw [this]
  exact test

end Low

section High

namespace Sheet

variable (S)

abbrev vector := torus 1 S.n

def scalar : S.vector ≃ S.letter where
  toFun x := x 0
  invFun z := fun _ => z
  left_inv _ := funext fun i => congrArg _ (Subsingleton.elim 0 i)
  right_inv _ := rfl

def highRaw : S.Core ≃ S.vector.prod S.grid :=
  S.lowRaw.trans (Equiv.prodCongr S.scalar.symm (Equiv.refl _))

def rawHigh (v : Fin M.r → ℝ) : Port S.vector S.Core :=
  (Stage.bare S.n S.n v (fun _ => 1)).trans (turn S.highRaw)

lemma high_get (v : Fin M.r → ℝ) (x : S.Core) :
    S.scalar ((S.rawHigh v).get x) = Tile.highTier v (Tile.rawTier (S.word x)) := by
  let y := S.lowRaw x
  have : atPoint y.2 = fun i => Digit.toReal (y.2 i) := by
    ext i; rw [atPoint, Digit.toReal, S.cast_n]
  change (y.1 : ZMod S.n) + row S.n v (atPoint y.2) 1 0 =
    (y.1 : ZMod S.n) + Digit.floor _ (v ⬝ᵥ fun i => Digit.toReal (y.2 i))
  rw [row, mul_one, add_zero, this, S.cast_n]
  rfl

def strokeRow (v : Fin M.r → ℝ) : Port S.Z S.Core :=
  (Port.left ..).trans (turn (Y := S.Word) (S.word.trans (S.tile.highClear v)))

def strokeBoth (v : Fin M.r → ℝ) : Port S.K S.Core :=
  (Port.right ..).trans (turn (Y := (digit S.c).prod S.K)
    ((S.word.trans (S.tile.highClear v)).trans (Equiv.prodAssoc ..)))

end Sheet

lemma high_eq (h : c.Valid) (p : Port S.Core A) (u : ℝ) (v : Fin M.r → ℝ) :
    c.tag ((S.high v).trans p) u =
      c.tag ((S.strokeRow v).trans p) u +
        (c.tag ((S.strokeBoth v).trans p) u + c.tag p (-u)) := by
  let g := ((S.word.trans (S.tile.highClear v)).trans (Equiv.prodAssoc ..))
  let j := (turn (Y := (digit S.c).prod S.K) g).trans p
  rw [add_comm _ (c.tag p _), ← tag_turn h (Y := (digit S.c).prod S.K) g p]
  have := split_left h j (-u)
  rw [neg_neg] at this
  change _ = _ + (c.tag j _ + c.tag ((Port.right ..).trans j) u)
  rw [this]
  exact (split_right h ((S.strokeRow v).trans p) u).symm

lemma high_row [EN.PredictionResults] {D : ℝ} (raw : Tile.RawTests M.r S.c S.f D)
    (h : c.Valid) (p : Port S.Core A) {u : ℝ} (hu : 0 ≤ u)
    {v : Fin M.r → ℝ} {J : ℝ} (hJ : 1 ≤ J) (hv : ∀ i, |v i| ≤ exp J) :
    dist (c.tag ((S.strokeRow v).trans p) u) (c.tag ((S.rawHigh v).trans p) u) ^ 2 ≤
      4 * (u^2 * (D * J)) := by
  let src := (S.strokeRow v).trans p
  let dst := (turn (Y := S.letter) S.scalar).trans ((S.rawHigh v).trans p)
  let w := (turn (Y := S.Word) S.word).trans p
  let : AddCommGroup S.letter := inferInstanceAs (AddCommGroup (ZMod S.n))
  rw [← tag_turn h S.scalar]
  refine dist_predict h (p := src) (q := dst) hu ?_ (Nat.card_congr (Digit.merge ..))
  have eq : dst.get = fun a => Tile.highTier v (Tile.rawTier (w.get a)) :=
    funext fun _ => S.high_get ..
  rw [eq]
  have b := predict_pre w (raw.high hJ hv)
  exact predict_via b S.tile.clear.symm fun _ => S.tile.clear.symm_apply_apply _

lemma dummy_get (x : S.Core) : ((S.low 0).get x).2 = (S.word x).2 := by
  let y : Fin M.r → Tile.Cell S.c S.f := (S.word x).2
  change y - Tile.lowBend (r := M.r) 0 (S.word x).1 = y
  have : Tile.lowBend (0 : Fin M.r → ℝ) (S.word x).1 = 0 := by
    ext; all_goals simp [Tile.lowBend, Tile.bend]
  rw [this,sub_zero]

lemma high_both [EN.PredictionResults] [Tile.ExposureAPI]
    {k : ℝ} {B : Pack.Box ℝ} {prec : ℝ} (valid : S.Valid k B prec)
    (h : c.Valid) (p : Port S.Core A) {u : ℝ} (hu : 0 ≤ u)
    {v : Fin M.r → ℝ} {J : ℝ} (hJ : 1 ≤ J) (hv : ∀ i, |v i| ≤ exp J) (err : B.err ≤ J) :
    dist (c.tag ((S.strokeBoth v).trans p) u) (c.tag ((S.low 0).trans p) u) ^ 2 ≤
      4 * (u^2 * (k * J)) := by
  obtain ⟨D,d,dk,ex⟩ := valid.exposure
  have zero := Tile.ExposureAPI.zero valid.box prec B.carrier
  have b := (ex.shear (B := 0) err hv (by intro; simp; positivity)
    (by simp; positivity)).predict zero
  let w := (turn (Y := S.Word) S.word).trans p
  have b' := predict_pre w b
  have fin := predict_extra b' (z := fun x => (S.word (p.get x)).2) Prod.snd
    (fun _ => dummy_get _)
  let : AddCommGroup S.K := inferInstanceAs (AddCommGroup (Tile.Kept M.r S.c S.f))
  rw [dist_comm]
  refine le_trans (dist_predict h hu (e := B.err + D*J) ?_ rfl) ?_
  · exact fin
  · gcongr
    linarith [mul_nonneg (show 0 ≤ k - D - 1 by linarith) (show 0 ≤ J by linarith)]


/-- High: remove coarse digit by a nearly static cold tag. -/
lemma contrast_high [EN.PredictionResults] [Tile.ExposureAPI]
    {k : ℝ} {B : Pack.Box ℝ} {prec : ℝ} (valid : S.Valid k B prec)
    {D : ℝ} (raw : Tile.RawTests M.r S.c S.f D)
    (h : c.Valid) (p : Port S.Core A) {u : ℝ} (hu : 0 ≤ u)
    {v : Fin M.r → ℝ} {J : ℝ} (hJ : 1 ≤ J) (hv : ∀ i, |v i| ≤ exp J) (err : B.err ≤ J) :
    dist (c.tag ((S.high v).trans p) u)
      (c.tag ((S.rawHigh v).trans p) u +
        (c.tag ((S.low 0).trans p) u + c.tag p (-u))) ^ 2 ≤
      8 * (u^2 * ((D+k) * J)) := by
  rw [high_eq h p]
  apply (dist2_add ..).trans
  rw [show 8 * (u^2 * ((D+k) * J)) =
    2 * (4 * (u^2 * (D * J)) + 4 * (u^2 * (k * J))) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add (high_row raw h p hu hJ hv)
    ((dist2_translate ..).trans (high_both valid h p hu hJ hv err))) (by norm_num)

end High

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal
