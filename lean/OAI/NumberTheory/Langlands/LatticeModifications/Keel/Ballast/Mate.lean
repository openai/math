module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Ballast.Trim
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ordinary
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Move an ordinary mate by paid steps
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Keel.Ballast

open Supply PIT Course Filter
open scoped Ac Topology

open Cube

variable {I : Type} {M : Machine I} {p : Lamps M} {s : Station I} {J : UFrame ℕ}
variable {x w : Qty} {b : ℚ} {n : ℕ} {t : Stride M n}

lemma Mate.sample (hs : s.Adjusted) (ht : t.Valid s w b) (hx : s.F.White x) :
    ∃ D m, Mate s x D m ∧ Fits s D m (full t.Y) := by
  obtain ⟨D,m,g,f,e⟩ := hs.sample_fixed ht.setup.usage hx
  exact ⟨_,_,⟨g,f.1,(Approaches.const hx.supports).congr (f.2.mono fun _ h => h.symm)⟩,e⟩

lemma paid_sub (t : Stride M n) (l) (i) : t.Y l i ⊆ full t.Y i :=
  fun _ h => Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ l,h⟩

variable {D : I → Tokens} {m : I → Marker}

lemma paid_fits (h : Fits s D m (full t.Y)) (l) : Fits s D m (t.Y l) :=
  h.narrow (.of_forall (paid_sub t l))

lemma Mate.next (d : Mate s x D m) (hs : s.Adjusted) (ht : t.Valid s w b) (l : Fin n)
    (f : Fits s D m (t.Y l)) (hx : s.F.White (x+w)) :
    Mate s (x+w) (fun i => D i ∪ t.Y l i) m := by
  have a := ht.setup.usage.mono (.of_forall (paid_sub t l))
  have z := d.clear.union ⟨a.spare.roleSpare,a.regular⟩
  have q : HasWidth s.U s.F (t.Y l) w :=
    ht.setup.approaches.congr ((ht.setup.pay l).mono fun _ h => h.symm)
  have r := d.price.union q f.disj
  refine ⟨?_,z,r⟩
  exact {
    white := hx
    width := Near.of_approaches hs.pad r
    allowed := d.spot.allowed.union a.toAllowed
    marked := by
      filter_upwards [d.spot.marked,f.before] with _ g h
      exact ⟨g.1.union h,g.2⟩
    gate := d.spot.gate
    trim := hs.trim _ z.spare
    plain := by filter_upwards [d.spot.plain,ht.quiet l] with _ g h using g.union h
  }

def stop (D : I → Tokens) (t : Stride M n) (u : Vtx n) (i : I) :=
  D i ∪ fill t.Y u i

lemma stop_false (t : Stride M n) : stop D t (fun _ => false) = D := by
  funext i
  simp [stop,fill]

lemma stop_step {u v : Vtx n} (t : Stride M n) {l} (e : Step u v l) :
    stop D t v = fun i => stop D t u i ∪ t.Y l i := by
  have w : (Finset.univ.filter fun j => v j = true) =
      insert l (Finset.univ.filter fun j => u j = true) := by
    ext j
    by_cases j = l
    · subst j; simp [e.tgt]
    · simp [*, e.same j ‹_›]
  funext i
  rw [stop,stop,fill,fill,w,Finset.biUnion_insert,Finset.union_assoc,Finset.union_comm (t.Y l i)]

lemma stop_fits (ht : t.Valid s w b) {u : Vtx n} {l}
    (f : Fits s D m (full t.Y)) (e : u l = false) :
    Fits s (stop D t u) m (t.Y l) := by
  have g := paid_fits (t := t) f l
  refine ⟨?_,g.before⟩
  filter_upwards [ht.setup.disj,g.disj] with i h d
  refine Finset.disjoint_union_left.mpr ⟨d,Finset.disjoint_left.mpr fun a ha => ?_⟩
  obtain ⟨j,hj,haj⟩ := Finset.mem_biUnion.mp ha
  have : j ≠ l := by rintro rfl; simp [e] at hj
  exact Finset.disjoint_left.mp (h this) haj

lemma Mate.stop (d : Mate s x D m) (hs : s.Adjusted) (ht : t.Valid s w b)
    (f : Fits s D m (full t.Y))
    (hx : ∀ v : Vtx n, s.F.White (x + level v • w)) (v : Vtx n) :
    Mate s (x + level v • w) (stop D t v) m := by
  induction h : level v using Nat.strong_induction_on generalizing v with
  | h r ih =>
    by_cases z : v = fun _ => false
    · subst v
      rw [stop_false, ← h]
      simpa only [level, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_smul, add_zero]
    obtain ⟨l,hl⟩ := Function.ne_iff.mp z
    let u := Function.update v l false
    have e : Step u v l :=
      ⟨Function.update_self ..,Bool.eq_true_of_not_eq_false hl,
        fun j a => Function.update_of_ne a ..⟩
    have e' : x + level v • w = x + level u • w + w := by
      rw [e.edge.level, add_smul, one_smul, add_assoc]
    rw [← h,e',stop_step t e]
    exact (ih (level u) (by rw [← h,e.edge.level]; omega) u rfl).next hs ht l
      (stop_fits ht f e.src) (e' ▸ hx v)

end OAI.NumberTheory.Langlands.LatticeModifications.Keel.Ballast
