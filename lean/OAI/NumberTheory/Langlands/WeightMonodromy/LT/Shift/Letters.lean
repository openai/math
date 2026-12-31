module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Lane
public import OAI.NumberTheory.Langlands.PagesProd
public import OAI.NumberTheory.Langlands.Traffic

import OAI.NumberTheory.Langlands.CAT0RadialCalculus

import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# The shift alphabet

* long word tape y, slots indexed by the realization;
* u short words indexed by monomials H;
* z finite carrier Z, later Taylor slots in integer coordinates.

On cells of a low reading, we erase a short word m on the
tape (along column g), also shifting u and z by functions of m.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

open ArithmeticGeometry.Langlands

open Word Real

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (c : Codec E K) (R : Rows G K) {H Z : Type} {a b n : ℕ}

abbrev U (K : Type) [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] (H : Type) (a : ℕ) := H → Word K a

abbrev Active (H Z : Type) (a n : ℕ) :=
  Tape R n × U K H a × Z

def pull (ha : a ≤ n) (g : G) : Expose (Tape R n) (Word K a) where
  tap := (Pi.evalAddMonoidHom _ ()).comp ((Tile.word c ha).keys Unit (redVec n (R.col g)))
  plug m _ := (Tile.word c ha).lift (redVec n (R.col g)) m
  tap_plug m := Tile.key_lift _ ((col_prim R g).map _) m
  plug_zero := by funext; simp [Tile.lift]

lemma pull_erase (ha : a ≤ n) (g : G) :
    (pull c R ha g).erase = erase c R ha g := by
  rw [erase, Tile.erase_eq _ Unit ((col_prim R g).map _)]
  ext; rw [Expose.erase_same, Expose.erase_same]; rfl

variable [AddCommGroup Z]

variable (ha : a ≤ n) (g : G) (d : U K H a) (σ : Word K a → Z)

def slip : Expose (Active R H Z a n) (Word K a) where
  tap := (pull c R ha g).tap.comp (AddMonoidHom.fst ..)
  plug m := ((pull c R ha g).plug m, m • d, σ m - σ 0)
  tap_plug := (pull c R ha g).tap_plug
  plug_zero := by simp

def low : Reading (Active R H Z a n) :=
  (slip c R ha g d σ).erase

/-- Cell label. The kept tape component is restricted (key zero),
while u and z components are unconstrained. -/
def tag (w : Active R H Z a n) : Active R H Z a n :=
  let e := pull c R ha g
  let m := e.tap w.1
  (w.1-e.plug m, w.2.1-m • d, w.2.2-σ m)

lemma low_same (w v) :
    (low c R ha g d σ).part.same w v ↔ tag c R ha g d σ w = tag c R ha g d σ v := by
  rw [low, Expose.erase_same]
  simp only [slip, tag, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub,
    AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_fst]
  simp [sub_sub_eq_add_sub, add_sub_right_comm _ (σ 0)]

def high (hb : b ≤ n) (h : G) : Reading (Active R H Z a n) :=
  (glance c R hb h).prod ⊥

variable [Fintype H] [Finite Z]

lemma low_energy : (low c R ha g d σ).negPoint.energy = a * bps K :=
  (Expose.energy_neg _).trans (log_word a)

variable {X : Type} [MetricSpace X] [Zero X] [CAT0Cone X]
variable (B : Book (Active R H Z a n) X)

theorem crossing {C} (hC : 0 ≤ C) (cross : Tile.Cross.{0} C)
    (hb : b ≤ n) (h : G) (sp : B.Sparse)
    (good : CheapWord c (red n (R.coeff (h * g⁻¹))) 0 (((b:ℝ)-a)*log c.base)) :
    -(B.rate * (laneFee c R C a n + goodFee c 0)) ≤
    pairing (B (high c R hb h).point) (B (low c R ha g d σ).negPoint) := by
  let f (y) := let m := (pull c R ha g).tap y; (m • d, σ m)
  let e : Equiv.Perm (Active R H Z a n) :=
    ⟨fun w => (w.1, w.2 - f w.1), fun w => (w.1, w.2 + f w.1),
      fun _ => by simp, fun _ => by simp⟩
  have A : low c R ha g d σ = ((erase c R ha g).prod ⊤).comap e := by
    ext
    rw [low_same, ← pull_erase]
    simp
    rw [Expose.erase_same]; exact Prod.ext_iff
  have D : high c R (H := H) (Z := Z) (a := a) hb h = ((glance c R hb h).prod ⊥).comap e := by
    ext; simp [high, e]
  rw [A, D, Reading.negPoint_comap, Reading.point_comap, Reading.negPoint_prod, Reading.point_prod,
    Reading.negPoint_top, Reading.point_bot, pairing_comm]
  rw [mul_add, neg_add, ← sub_eq_add_neg, sub_le_iff_le_add]
  refine (abs_le.mp (lane c R hC cross ha hb g h _ (sp.relabel e).left)).1.trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (cheap_gain c ha hb le_rfl (by rwa [zero_add])) B.rate_nonneg)

variable {M : Type} [AddCommGroup M] (e : Expose Z M)

def watch : Reading (Active R H Z a n) :=
  (⊥ : Reading _).prod ((⊤ : Reading _).prod e.digits)

omit [Fintype H] [Finite Z] in
theorem watch_le (h : ∀ m, e.tap (σ m) = 0) :
    watch R e ≤ low c R ha g (0 : U K H a) σ := by
  rw [Reading.le_def, Partn.le_def]
  intro w v t
  rw [low_same] at t
  simp [tag] at t
  simp [watch, e.digits_same]
  exact ⟨t.2.1, by simpa [h] using congrArg e.tap t.2.2⟩

variable (hb : b ≤ n)

def hole : Reading (Active R H Z a n) :=
  (front c R hb).prod ((⊥ : Reading _).prod e.erase)

def auxiliary : Reading (Active R H Z a n) :=
  (front c R hb).prod ⊤

lemma budget :
    (hole c R (H := H) (a := a) e hb).part.mass = width R b + (log (Nat.card Z) - log (Nat.card M)) := by
  rw [hole, ← Reading.energy_point, Reading.point_prod, Reading.point_prod, Reading.point_bot,
    BookPoint.energy_prod, BookPoint.energy_prod, BookPoint.energy_zero, zero_add,
    Reading.energy_point, front_mass, Reading.energy_point, ← e.energy_neg, Reading.energy_negPoint]
  ring

theorem balance :
    coneAdd (B (watch R e).point) (B (hole c R e hb).negPoint) =
    B (auxiliary c R hb).negPoint := by
  have i : (hole c R (H := H) (a := a) e hb).Indep (watch R e) := by
    let p : Active R H Z a n ≃ ((Tape R n × e.tap.ker) × (U K H a × M)) :=
      ((Equiv.prodAssoc ..).symm.trans
        ((Equiv.refl _).prodCongr (e.equiv.trans (Equiv.prodComm ..)))).trans
        (Equiv.prodProdProdComm ..)
    have h : Equip (fun w => ((p w).1, (p w).2)) := Equip.equiv p
    apply Reading.Indep.of_equip h
    · rw [Partn.le_def]
      intro w v t
      change (w.1, e.keep w.2.2) = (v.1, e.keep v.2.2) at t
      simp [hole]
      exact ⟨by simp [(Prod.mk.inj t).1], (Prod.mk.inj t).2⟩
    · rw [Partn.le_def]
      intro w v t
      simp [watch]
      exact Prod.ext_iff.mp t
  have eq : i.joint = auxiliary c R hb := by
    ext
    rw [i.joint_part, Partn.same_sup]
    simp only [hole, auxiliary, watch]
    simp [Prod.ext_iff]
    rw [← @Partn.same_top Z, ← e.erase_digits, Partn.same_sup]
    tauto
  rw [coneAdd_comm, B.negAdd_joint i, eq]

def across : R.ι ⊕ H → Word K a :=
  Sum.elim (redVec a (R.col g)) d

def read : Active R H Z a n →+ (Unit → R.ι ⊕ H → Word K a) where
  toFun w k := Sum.elim (reduce ha ∘ w.1 k) w.2.1
  map_zero' := by funext k i; cases i <;> simp
  map_add' _ _ := by funext k i; cases i <;> simp

lemma read_equip : Equip (read R (H := H) (Z := Z) ha) := by
  apply Equip.of_add (map_add _)
  intro f
  choose t ht using reduce_surjective (K := K) ha
  refine ⟨(fun k i => t (f k (.inl i)), f () ∘ Sum.inr, 0), ?_⟩
  funext k i; cases i
  · exact ht _
  · rfl

def shortStripe : Stripe (Active R H Z a n) (Unit → R.ι ⊕ H → Word K a) where
  base := ⊥
  x := read R ha
  equip := ((read_equip R ha).pair_trivial (Reading.equip _) (by intros; exact Quotient.sound trivial)).swap

theorem mark :
    (shortStripe R (H := H) (Z := Z) ha).full.part.mass =
    Nat.card (R.ι ⊕ H) * (a * bps K) := by
  rw [Partn.mass, Partn.count_eq _ (read_equip R ha).surjective]
  · rw [Nat.card_fun, Nat.card_fun]
    simp only [Nat.cast_pow, log_pow, log_word]
    simp
  · ext
    rw [Stripe.full_same]
    simp [shortStripe]

omit [Fintype H] [Finite Z] in
private lemma plug (m k) :
    read R ha ((slip c R ha g d σ).plug m) k = m • across R g d := by
  funext i
  rcases i with i|i
  · have e : (Tile.word c ha).top ∘ redVec n (R.col g) = redVec a (R.col g) :=
      funext fun _ => reduce_red ha _
    exact congrFun (((Tile.word c ha).top_lift (redVec n (R.col g)) m).trans
      (congrArg (m • ·) e)) i
  · rfl

theorem short_add :
    coneAdd (B (low c R ha g d σ).negPoint) (B (shortStripe R ha).full.point) =
    B ((shortStripe R ha).coHyp (across R g d)).point := by
  let e := slip c R ha g d σ
  have t (v w) (h : read R ha v = read R ha w) : e.tap v = e.tap w := by
    have h' : (Tile.word c ha).top ∘ v.1 () = (Tile.word c ha).top ∘ w.1 () :=
      funext fun i => congrFun (congrFun h ()) (.inl i)
    change (Tile.word c ha).key _ (v.1 ()) = (Tile.word c ha).key _ (w.1 ())
    simp only [Tile.key, h']
  refine e.neg_add B ?_ ?_
  · rw [Reading.le_def, Partn.le_def]
    intro v w h
    rw [e.erase_same] at h
    rw [Stripe.coHyp_same]
    refine ⟨trivial, fun k => ⟨e.tap v - e.tap w, ?_⟩⟩
    rw [sub_smul, ← plug c R ha g d σ _ k, ← plug c R ha g d σ _ k]
    have h' := congrFun (congrArg (read R ha) h) k
    simp only [map_sub, Pi.sub_apply] at h'
    exact sub_eq_sub_iff_sub_eq_sub.mp h'
  · ext v w
    rw [Partn.same_sup, e.digits_same, Stripe.coHyp_same, Stripe.full_same]
    constructor
    · rintro ⟨same, -, hh⟩
      obtain ⟨m, hm⟩ := hh ()
      have h : read R ha (v-w) = read R ha (e.plug m) := by
        funext k
        rw [map_sub, plug]
        exact hm
      have h' := t _ _ h
      rw [map_sub, same, sub_self, e.tap_plug] at h'
      rw [← h', zero_smul, sub_eq_zero] at hm
      exact ⟨trivial, funext fun _ => hm⟩
    · rintro ⟨-, h⟩
      exact ⟨t _ _ h, trivial, fun _ => ⟨0, by rw [h, sub_self, zero_smul]⟩⟩

def lengthen {A V L : Type} [Finite A] [Nonempty A] [Finite V] [Nonempty V]
    (s : Stripe A L) : Stripe (A × V) L where
  base := s.base.prod ⊥
  x w := s.x w.1
  equip := (s.equip.comp Equip.prod_fst).weaken (Reading.equip _) (s.equip.right.comp Equip.prod_fst)
    (fun x y h => Quotient.sound (show ((s.base.prod ⊥).part.same x y) from
      ⟨(show s.base.part.same x.1 y.1 from Quotient.exact h), trivial⟩)) (fun _ _ => id)

def longStripe : Stripe (Active R H Z a n) (Unit → R.ι → Word K (n-b)) :=
  lengthen ((Tile.word c hb).sufStripe Unit R.ι)

omit [AddCommGroup Z] [CAT0Cone X] in
private lemma widen (r : Reading (Tape R n)) :
    B (r.prod ⊥).point = B.left r.point := by
  rw [Reading.point_prod, Reading.point_bot]; rfl

theorem long_add (h : G) :
    coneAdd (B (high c R hb h).point) (B (longStripe c R hb).base.point) =
    B ((longStripe c R hb).line (redVec (n-b) (R.row h))).point := by
  have l (v) : (longStripe c R (H := H) (Z := Z) (a := a) hb).line v =
      (((Tile.word c hb).sufStripe Unit R.ι).line v).prod ⊥ := by
    ext; simp [Stripe.line_same, longStripe, lengthen]
  have e : (Tile.word c hb).tail ∘ redVec n (R.row h) = redVec (n-b) (R.row h) :=
    funext fun _ => reduce_red (by omega) _
  rw [l, ← e, high, widen, show (longStripe c R hb).base = (front c R hb).prod ⊥ from rfl, widen, widen]
  exact (Tile.word c hb).peek_add_pre B.left ((row_prim R h).map _)

theorem long_offset :
    coneAdd (B (longStripe c R hb).full.point) (B (auxiliary c R hb).negPoint) =
    B (longStripe c R hb).base.point := by
  have f : (longStripe c R (H := H) (Z := Z) (a := a) hb).full =
      ((Tile.word c hb).sufStripe Unit R.ι).full.prod ⊥ := by
    ext; simp [Stripe.full_same, longStripe, lengthen, -Tile.full_sufStripe]
  rw [f, Tile.full_sufStripe, widen, Reading.point_top,
    show (longStripe c R hb).base = (front c R hb).prod ⊥ from rfl, widen,
    auxiliary, Reading.negPoint_prod, Reading.negPoint_top, coneAdd_comm]
  exact B.left.neg_add_full (front c R hb)

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
