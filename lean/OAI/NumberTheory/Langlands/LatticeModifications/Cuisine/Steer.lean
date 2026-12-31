module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Pump
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Panel.Runway
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Arc
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-! # Validity of panel flight -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Cube Finset

variable {n : ℕ}

lemma stripe_disj (k : ℕ) : Pairwise fun i j : Fin n => Disjoint (stripe k i) (stripe k j) := by
  intro i j h
  apply disjoint_left.mpr
  simp [stripe, h.symm]

lemma stripes_mono (k) : Monotone (stripes (n := n) k) := by
  intro v w h z hz
  simp only [stripes, mem_filter] at *
  refine ⟨hz.1, ?_⟩
  exact top_unique (hz.2.ge.trans (h z.1))

lemma stripes_diff (k) {v w : Vtx n} (e : Edge v w) :
    stripes k w \ stripes k v = stripe k e.step.choose := by
  have s := e.step.choose_spec
  ext z
  rw [stripe, mem_product]
  by_cases h : z.1 = e.step.choose
  · simp [stripes, h, s.src, s.tgt]
  · simp [stripes, h, s.same _ h]

lemma stripe_card (k) (i : Fin n) : (stripe k i).card = k.factorial := by simp [stripe]

lemma Plan.width {K F x m E k} {word : Pin n k → Tokens} (h : Plan K F x m E word) (j) :
    Tokens.width ((stripe k j).biUnion word) = x := by
  rw [Arc.uniform_width h.disj (fun a => (h.chip a).width), stripe_card,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  simp [mesh, Nat.factorial_ne_zero]



variable {I : Type} {M : Machine I}
  {s : Station I} {x : Qty} {m : Option ℕ} {E : I → Tokens}
  {k : I → ℕ} {P : ∀ i, Pump (M.R i) n (k i)}

lemma fly_gain (i) (v) :
    ((fly k P).q i).gain v = deg (fill (fly k P).Y v i) := by
  have e : stripes (k i) v = (univ.filter fun j => v j).biUnion (stripe (k i)) := by
    ext z
    simp only [stripes, stripe, mem_filter, mem_product, mem_univ, mem_biUnion, mem_singleton]
    simp
  change deg ((stripes (k i) v).biUnion _) = _
  rw [e, biUnion_biUnion]
  rfl

namespace Materials

variable (h : Materials s x m E P)
include h

lemma sub : ∀ᶠ i in s.U.f, (fly k P).all i ⊆ E i := by
  filter_upwards [h.plan] with i hi
  exact biUnion_subset.mpr fun _ _ =>
    biUnion_subset.mpr fun a _ => (hi.chip a).inside

lemma performs : Performs s (fly k P).q (fly k P).f := by
  filter_upwards [h.plan] with i hi v w e
  have le := stripes_mono (k i) e.le
  have grade := (P i).grade_split hi.disj le
  rw [stripes_diff _ e] at grade
  refine ⟨grade, fun j => Eq.trans ((P i).walk (fun _ => ()) hi.disj j le (stripes_diff _ e)) ?_⟩
  rw [Panel.grab, AF.map_seq]
  rfl


lemma sound : ∀ᶠ i in s.U.f, ((fly k P).q i).Sound := by
  filter_upwards [h.plan, h.rank] with i hi r
  have a := (P i).sound (fun _ => ()) hi.disj (fun j _ => r j)
  refine ⟨a.rank, ?_, fun j _ => a.id j _, fun j _ _ _ e e' =>
    a.seq j (stripes_mono _ e) (stripes_mono _ e')⟩
  change deg ((stripes (k i) (⊥ : Vtx n)).biUnion _) = _
  have z : stripes (k i) (⊥ : Vtx n) = ∅ := by
    ext
    simp only [stripes, mem_filter, Pi.bot_apply]
    simp
  rw [z, biUnion_empty, deg_empty]

variable {d : Roles I}

lemma valid (supp : s.F.supports x) (nn : 0 ≤ x) (l : Lanelet s d E) :
    (fly k P).Valid s x where
  sound := h.sound
  performs := h.performs
  setup := {
    nonneg := nn
    approaches := .const supp
    disj := h.plan.mono fun i p _ _ ne =>
      ((P i).join p.disj (stripe_disj _ ne)).disj
    pay j := h.plan.mono fun _ p => p.width _
    rank := h.sound.mono fun _ a => a.rank
    usage := { l.toUsage.mono h.sub with
      roles := .of_forall fun _ _ _ => trivial }
  }
  plain := h.plan.mono fun _ p _ t ht => by
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp ht
    exact (p.chip a).plain _ ha
  gain := .of_forall fly_gain
  single := by
    obtain ⟨r, a⟩ := l.single
    refine ⟨r, ?_⟩
    filter_upwards [a, h.sub] with i a b t ht using a t (b ht)


lemma free (l : Lanelet s d E) {A} (fresh : ∀ᶠ i in s.U.f, Disjoint (A i) (E i)) :
    (fly k P).Free s.U d A := by
  constructor
  · filter_upwards [h.sub, fresh] with i u a using a.mono_right u
  · filter_upwards [h.sub, l.roles] with i u a t ht using a t (u ht)

end Materials
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
