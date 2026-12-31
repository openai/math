module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Challenge.TokenClock
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Challenge.Raw
public import OAI.NumberTheory.Langlands.Pocket
import OAI.NumberTheory.Langlands.Equip.EquipPlus

/-!
# Arithmetic pocket at a low layout label

The hidden token lives on a designated side; it lifts to one integer
used on all bank coordinates of **both** sides in rank calibration.
We also construct the two common stripes through which prefixes are
charged.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Challenge

open ArithmeticGeometry.Langlands

open NumberField

variable (c : Challenge) (t : ℕ)

private theorem onto (i : c.C.Ax ↪ c.C.I)
    (y : ∀ k, c.Chip t (c.C.side (i k))) :
    ∃ x : c.Page t, ∀ k, x (i k) = y k := by
  refine ⟨∑ k, Pi.single (i k) (y k), fun k => ?_⟩
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · rw [Pi.single_eq_same]
  · exact fun l _ h => Pi.single_eq_of_ne (i.injective.ne (Ne.symm h)) _
  · simp

def hideMap : c.Page t →+ (c.C.Ax → c.Token t) where
  toFun x k := Word.reduce (c.tev_le t) (x (.src (c.rank,k)))
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

def hideStripe : Stripe (c.Page t) (Unit → c.C.Ax → c.Token t) where
  base := ⊥
  x x _ := c.hideMap t x
  equip := by
    have h : Equip (fun x (_ : Unit) => c.hideMap t x) := by
      refine .of_add (fun _ _ => funext fun _ => map_add _ _ _) (fun y => ?_)
      choose a ha using fun k => Word.reduce_surjective (c.tev_le t) (y () k)
      obtain ⟨x, hx⟩ := c.onto t ((c.C.out c.rank).trans c.C.src) a
      refine ⟨x, funext fun _ => funext fun k => ?_⟩
      exact (congrArg (Word.reduce (c.tev_le t)) (hx k)).trans (ha k)
    exact (h.pair_trivial (Reading.equip ⊥) (fun _ _ => Quotient.sound trivial)).swap

def maskStripe (j : Fin c.C.amp) (s : Bool) :
    Stripe (c.Page t) (Unit → c.C.Ax → c.Chip t s) where
  base := ⊥
  x x _ k := x (.mask j (s,k))
  equip := by
    have h : Equip (fun (x : c.Page t) (_ : Unit) k => x (.mask j (s,k))) := by
      refine .of_add (fun _ _ => rfl) (fun y => ?_)
      obtain ⟨x, hx⟩ := c.onto t ((c.C.out s).trans (c.C.mask j)) (y ())
      exact ⟨x, funext fun _ => funext hx⟩
    exact (h.pair_trivial (Reading.equip ⊥) (fun _ _ => Quotient.sound trivial)).swap

variable {c} {k : c.C.Ax}

lemma maskStripe_line (j : Fin c.C.amp) {s : Bool} {a}
    (h : c.Prim s a k) :
    (c.maskStripe t j s).line (fun i => Word.mk _ (a i)) = h.read t j := by
  ext x y
  rw [Stripe.line_same]
  exact ⟨fun h => h.2 (), fun h => ⟨trivial, fun _ => h⟩⟩

variable (c)

/-- Credentials of a low label. -/
structure Coin (k : c.C.Ax) where
  u : AbsGal c.P.F
  prim : c.Prim c.rank (c.redSide.low u) k

namespace Coin

variable {c} (a : c.Coin k)

def col : c.C.Ax → c.Token t :=
  fun i => Word.mk _ (c.redSide.low a.u i)

def piv : (c.Token t)ˣ := ((a.prim.unit).map (Word.mk _)).unit

/-- Add the token contributions on the bank. -/
def put (z : c.Token t) : c.Page t
  | .src (s,i) =>
      if s = false ∨ c.rank = true then
        (c.P.sheet s).codec.red _ (c.redSide.codec.τ z) *
          Word.mk _ ((c.P.sheet s).low a.u i)
      else 0
  | _ => 0

lemma put_fresh (z : c.Token t) {i} (h : i ∉ c.bank) : a.put t z i = 0 := by
  cases i
  case src o =>
    rcases o with ⟨_,_⟩
    exact ite_eq_right h
  all_goals rfl

lemma hideMap_put (z : c.Token t) :
    c.hideMap t (a.put t z) = z • a.col t := by
  funext i
  change Word.reduce (c.tev_le t) (a.put t z (.src (c.rank,i))) = _
  rw [put, ite_eq_left (by cases c.rank <;> simp), map_mul, Codec.reduce_red, Word.reduce_mk]
  exact congrArg (· * a.col t i) (c.redSide.codec.red_τ z)

def pocket : Pocket (c.Page t) (c.Token t) where
  showData := a.put t
  read := {
    toFun x := c.hideMap t x k * ↑((a.piv t)⁻¹)
    map_zero' := by simp
    map_add' _ _ := by simp [add_mul] }
  section_data z := by
    change _ * _ = z
    rw [hideMap_put]
    change z * ↑(a.piv t) * _ = _
    exact Units.mul_inv_cancel_right ..

lemma hideMap_ker : (c.hideMap t).ker ≤ (a.pocket t).read.ker := by
  rintro x (hx : c.hideMap t x = 0)
  change c.hideMap t x k * _ = 0
  rw [hx, Pi.zero_apply, zero_mul]

lemma ker_of_bank (x : c.Page t) (hx : ∀ i ∈ c.bank, x i = 0) :
    x ∈ (a.pocket t).read.ker := by
  apply a.hideMap_ker
  rw [AddMonoidHom.mem_ker]
  funext i
  change Word.reduce (c.tev_le t) (x (.src (c.rank,i))) = 0
  rw [hx _ ((c.src_mem_bank _).mpr (by cases c.rank <;> simp)), map_zero]

lemma fresh_peek (f : Reading (c.Page t)) (h : c.Fresh t f) :
    f ≤ (a.pocket t).peek :=
  (a.pocket t).le_peek f (fun x z => h _ _ (fun i hi => by
    change x i = x i + a.put t z i
    rw [a.put_fresh _ _ hi, add_zero]))

/-- Token negative reading in the local book. -/
def debt : BookPoint (c.Page t) := (a.pocket t).token

lemma energy : (a.debt t).energy = Real.log (Nat.card (c.Token t)) :=
  (a.pocket t).energy_token

variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X] (B : Book (c.Page t) X)

lemma spend :
    coneAdd (B (a.debt t)) (B (c.hideStripe t).full.point) =
      B ((c.hideStripe t).coHyp (a.col t)).point :=
  (a.pocket t).spend_stripe _ _ (a.hideMap_put t) (a.hideMap_ker t) B _ rfl (fun _ => rfl)

lemma pair_fresh (f : Reading (c.Page t)) (h : c.Fresh t f) :
    pairing (B (a.debt t)) (B f.point) = 0 :=
  (a.pocket t).pairing_token_pos B (a.fresh_peek t _ h)

lemma pair_bank (T : Set c.C.I) (h : c.bank ⊆ T) :
    pairing (B (a.debt t)) (B (c.coords t Tᶜ).negPoint) = B.rate * Real.log (Nat.card (c.Token t)) :=
  (a.pocket t).pairing_token_neg B
    (a.fresh_peek t _ (c.fresh_coords t (Set.compl_subset_compl.mpr h)))

omit [CAT0Cone X] in
lemma pair_fresh_neg (T : Set c.C.I) (h : T ⊆ c.bankᶜ) :
    pairing (B (a.debt t)) (B (c.coords t Tᶜ).negPoint) = 0 := by
  let f : (c.Page t) →+ ((i : ↥(Tᶜ)) → c.Chip t (c.C.side i)) :=
    { toFun := fun x i => x i, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine (a.pocket t).pairing_token_free_neg f B ?_ (fun _ _ => Iff.rfl)
  rintro x (hx : f x = 0)
  exact a.ker_of_bank t x (fun i hi => congrFun hx ⟨i, fun h' => h h' hi⟩)

end Coin

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Challenge
