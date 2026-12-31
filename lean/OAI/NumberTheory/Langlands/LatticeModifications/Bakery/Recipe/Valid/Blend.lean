module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Recipe.Valid.Rates
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Double
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Combining ordinary coupons
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Pillar Supply

variable {I σ : Type} {M : Machine I} {s : Station I} {p : Lamps M}
    {H : Type} [AddCommGroup H] {O : Orchard σ}
    {D ι : Type} [AddCommGroup D]

namespace Recipe

open Filter
variable {q : Annual s p O H} {r : Recipe q D} {h : Heading D ι}

namespace Valid

variable {x : Qty} {a b : D}
    (g : r.Valid h) (v : q.Ready)
include g v
variable (t : Mild s)

include t

lemma double_post {y A m B k} (z : r.zone x a) (e : r.zone y b)
    (together : r.zone (x+y) (a+b))
    (wa : OrdMark s x A m) (wb : OrdMark s y B k)
    (f : Fits s A m B) :
    q.Post (r.aperture (a+b)) (fun i => A i ∪ B i) m := by
  obtain ⟨u,_,w⟩ := wa.double_union wb t.pad t.union f
  refine ⟨⟨?_, ?_⟩,u,w⟩
  · have i : s.variety (x+y) (s.here (x+y)) := ⟨le_rfl,
      fun _ => le_add_of_nonneg_right (Rat.cast_nonneg.mpr t.pad)⟩
    exact (g.wide together _ i).1
  · have attained := ((Station.attained_near wa.width).add
      (Station.attained_near wb.width)).congr (z := fun i => Tokens.width (A i ∪ B i))
        (f.disj.mono fun _ h => (Tokens.width_union h).symm)
    unfold Annual.z
    rw [attained.temper_eq, map_add, ← Prod.mk_add_mk, map_add]
    exact v.sound.wide_add (g.post z wa).ok.2 (g.post e wb).ok.2

omit g t in
lemma due_or (r : Recipe q D) (a b i j) :
    r.due (a+b) (i||j) ≤ r.due a i + r.due b j := by
  rw [due_add]
  cases i
  · cases j
    · exact le_rfl
    intro s
    change r.fee a s + q.W + r.fee b s ≤ r.fee a s + (r.fee b s + q.W)
    linarith
  cases j
  · exact le_rfl
  exact fun _ => add_le_add le_rfl (Orchard.le_addC (r.fee b) v.window.le _)

open scoped Ac

lemma pays [WageKit]
    (trans : ∀ {m} {X : ∀ i, (p i).C} {P Q R : ∀ i, Sb (X i)},
      Ble s p m P Q → Ble s p m Q R → Ble s p m P R)
    {y} (e : r.zone y b) (u : r.duo.Raises y b) (j) :
    r.duo.Pays s y b (r.duo.cut b j) j where
  raises := u
  free := g.free v
  blend {x a} z i A B m k wa wb f := by
    have l := WageKit.ledger v
    have both := u _ _ z
    have post := g.double_post v t z e both wa wb f
    have va := g.due v z i
    have vb := g.due v e j
    have hi := (l.report post).anti _ _
      (g.due v both (i||j)) (va.add vb) (due_or v r a b i j)
    apply trans _ hi
    rw [map_add] at post ⊢
    exact l.ble (v.funds (g.post z wa) (g.post e wb) post
      ⟨f,Eventually.of_forall fun _ => rfl⟩ _ _ va vb)

end Valid

end Recipe

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
