module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Reports
public import OAI.NumberTheory.Langlands.LatticeModifications.RunCost
import OAI.NumberTheory.Langlands.LatticeModifications.SalaryGap
import OAI.NumberTheory.Langlands.LatticeModifications.SparkGap

/-!
# Positive wage tests

On an ordinary-word tile (all edges paid for by authorized increments).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar

open Cube PIT Supply Filter
open scoped Ac

lemma shelf_to_road {σ τ I : Type} {U : UFrame I} {c : Cash U}
    {O : Orchard σ} {P : Orchard τ} (R : P.Road O)
    {H : I → Studio} {X : Wire H} {z} {S}
    (h : Shelved H (O.native.yard ⊤ ⊤) c z (X := X) S) :
    Shelved H (R.yard ⊤ ⊤) c z S where
  anti := h.anti
  cover := h.cover
  strip a w hw p := h.strip a w hw ⟨p.tick,p.tick',p.strip⟩
  tail a W F r hW hr :=
    h.tail a W F r hW (fun s t u v e =>
      let y := hr s t u v e
      ⟨y.tick,y.tick',y.strip⟩)

section
variable {α : Type} [DecidableEq α] {N : Ac.{0}} [Tensor N] (g : Graded N (α → ℤ))

omit [DecidableEq α] in
private lemma first (x) (p : 0 = x) (a) (l : x+a=a) (r : a+x=a) :
    let u := castArrow rfl (congrArg g.v p) g.unit.hom
    u.IsIso ∧ u ▷ₐ _ ≫ₐ g.mul l = (tLUnit _).hom ∧
      _ ◁ₐ u ≫ₐ g.mul r = (tRUnit _).hom := by
  subst x
  exact ⟨g.unit.hom_isIso,g.lunit a,g.runit a⟩

lemma valid_inventory (G) : g.book.Valid G where
  unit_iso := (first g (deg ∅) deg_empty.symm 0 (by simp) (by simp)).1
  assoc a b c d _ := by
    simp only [Graded.book,dite_eq_left a.add,dite_eq_left b.add,dite_eq_left c.add,dite_eq_left d.add]
    apply g.assoc
  braid a _ := by
    simp only [Graded.book,dite_eq_left a.add,dite_eq_left a.symm.add]
    apply g.braid
  lunit {A} _ := by
    have e : deg ∅ + deg A = deg A := by simp
    simp only [Graded.book,dite_eq_left e]
    exact (first g _ deg_empty.symm _ e (by simp)).2.1
  runit {A} _ := by
    have e : deg A + deg ∅ = deg A := by simp
    simp only [Graded.book,dite_eq_left e]
    exact (first g _ deg_empty.symm _ (by simp) e).2.2

end

namespace Annual

variable {I σ H : Type} {M : Machine I} {s : Station I} {p : Lamps M}
variable {O : Orchard σ} [AddCommGroup H]
variable {q : Annual s p O H}
variable {n : ℕ} {τ : Type} {P : Orchard τ} {R : P.Road O}

lemma Clears.works {Y} {x : Button M Y} {j h} {e : P.Note} {A B m}
    (k : q.Clears x j (R.pull e.a) h A B m) :
    Works q.shop (R.yard ⊤ ⊤) (q.cash m) x
      (fun i => (M.book i).mul (A i) (Y i) (B i))
      (q.z h A) (q.z (h+j) B) (q.shelf h A) (q.shelf (h+j) B) (some e) := by
  erw [Works]
  constructor
  · intro a b leap ha hb
    change O.Fee at a b
    have : b = a + R.pull e.a := sub_eq_iff_eq_add'.mp leap.2
    subst b
    exact k.carry a ha.valid hb.valid
  · intro a b w leap hw ha hb
    change O.Fee at a b
    have : b = a + R.pull e.a := sub_eq_iff_eq_add'.mp leap.2
    subst b
    exact k.mono a (Orchard.Road.paid ha) (Orchard.Road.paid hb) w hw

section
variable {Y : Fin n → I → Tokens}
variable (q) (T : Net R n) (h : Vtx n → H) (A : Vtx n → I → Tokens)
  (x : ∀ j, Button M (Y j))

def day : Session q.shop T where
  P j := q.wire (Y j)
  X u := q.wire (A u)
  S u := q.shelf (h u) (A u)
  x := x
  f u v j _ i := (M.book i).mul (A u i) (Y j i) (A v i)

def Posted (m) :=
  ∀ u, T.Has u → q.Post (h u) (A u) m ∧ T.z u = q.z (h u) (A u)

variable {q T h A} {m}

lemma Posted.job (p : q.Posted T h A m) {j} {y : Button M (Y j)} {e : P.Note} {d}
    (k : q.Earns y d (R.pull e.a))
    (moves : ∀ u v, Step u v j → T.Has u →
      h v = h u + d ∧ Later s (A u) (Y j) (A v) m) :
    (q.day T h A x).Job (q.cash m) j y (some e) := by
  intro u v st hu
  obtain ⟨s₁,x₁⟩ := p u hu
  obtain ⟨s₂,x₂⟩ := p v (Canal.Pumps.adv st.edge hu)
  obtain ⟨z,c⟩ := moves u v st hu
  rw [x₁,x₂]
  dsimp only [day]
  rw [z] at s₂ ⊢
  exact (k.clears _ _ _ _ s₁ s₂ c).works

variable {x}

lemma Ready.day (p : q.Ready) (t : T.Pairable) (z : q.Posted T h A m)
    (hop : ∀ j, q.Hopped T h A m j (x j)) :
    (q.day T h A x).Ready (q.cash m) where
  tile := t
  shelf u hu := by
    rw [(z u hu).2]
    exact shelf_to_road R (p.stock _ _ _ (z u hu).1).shelf
  rank j := by
    obtain ⟨_,_,_,k,_⟩ := hop j
    exact k.earns.rank
  job j := by
    obtain ⟨_,_,a,k,m⟩ := hop j
    rw [a]
    exact z.job x k.earns m
  raises j e higher := by
    obtain ⟨d,_,a,k,m⟩ := hop j
    rw [a] at higher
    cases e with
    | none => contradiction
    | some e =>
      change P.Up ⊤ d e at higher
      obtain ⟨y,b,l⟩ := k.raises e.a (higher.x ▸ higher.plays.live) higher.le
      exact ⟨y,b,z.job x l m⟩

lemma hopped_union (hop : ∀ j, q.Hopped T h A m j (x j)) :
    ∀ᶠ i in s.U.f, ∀ u v j, Step u v j → T.Has u →
      CatWords (A u i) (Y j i) (A v i) := by
  iterate 5
    apply eventually_all.mpr
    intro
  rename_i u v j st hu
  obtain ⟨_,_,_,_,k⟩ := hop j
  obtain ⟨_,d,e⟩ := k _ _ st hu
  filter_upwards [d.disj,e] with i hi ei using ⟨hi,ei.symm⟩

end

lemma Ready.cubic [Kit.{1}] (p : q.Ready) : q.Cubic R := by
  intro n T t h A m z Y E f x play hop k hk
  let d := q.day T h A x
  let r : d.Mixing := fun i => ⟨E i,fun j => (f j).val i⟩
  have v := p.day t z hop
  have a : d.Active s.U r d.x := play
  refine v.clean a hk ?_
  filter_upwards [play,hopped_union hop] with i play cat
  intro _
  exact Fire.bolt_local play _ (b := M.book i)
    (A := fun u => A u i)
    (fun u _ => ⟨_,valid_inventory _ _,le_refl _⟩)
    (fun st l => cat _ _ _ st (le_trans hk l))

lemma Ready.carriage {Y : Fin n → I → Tokens} {E : Battery M}
    {f : ∀ t, StepOp (Y t) E} {x : ∀ t, Button M (Y t)}
    (v : q.Ready) (play : Plays s f x) {t j b}
    (earn : q.Earns (x t) j b)
    {h A B m} (z : q.Post h A m) (z' : q.Post (h+j) B m) (l : Later s A (Y t) B m) :
    q.Pushes h A B m (f t) j b := by
  intro a ha hb
  apply ble_of_incl (X := fun i => q.wire B i ⊗ₒ E i) v.toValid
  have g := (earn.clears _ _ _ _ z z' l).carry a ha hb
  apply g.congr'
  filter_upwards [play] with i hi
  refine congrArg (· / _) ?_
  exact (hi.cost (G := q.G i) t (q.shelf h A a i)
    ((M.book i).mul (A i) _ (B i)) (q.shelf (h+j) B (a+b) i)).symm

lemma Ready.flat (v : q.Ready) : q.Flat R := by
  intro n T t a h A m z shape k hk
  have g := shelf_to_road R (v.stock _ _ _ z).shelf
  exact Canal.still_clean ((book_iff ..).mp g) t a shape hk

end Annual
end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
