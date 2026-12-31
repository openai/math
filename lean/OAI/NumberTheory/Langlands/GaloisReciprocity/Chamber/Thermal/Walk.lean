module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Bath
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Tag
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Walk calculus

Schedules of heating ticks reading specified partitions.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

variable {A B C : Alphabet} {S : Static} (T : Thermal S) {m n : ℕ}

namespace Thermal

variable {T} {X Y : S.Flag A} {r s : A → A → Prop}

lemma reads_tag (T : Thermal S) (p : Port B A) :
    T.Reads (T.tag p 1) (fun x y => p.get x = p.get y) :=
  ⟨_, p, rfl, fun _ _ => Iff.rfl⟩

lemma Reads.congr (h : T.Reads X r) (e : ∀ x y, r x y ↔ s x y) :
    T.Reads X s :=
  (show r = s from funext fun _ => funext fun _ => propext (e ..)) ▸ h

lemma Reads.eq (h : T.Reads X r) (k : T.Reads Y r) : X = Y := by
  obtain ⟨_,p,rfl,h⟩ := h
  obtain ⟨_,q,rfl,k⟩ := k
  exact T.tag_fibers p q zero_le_one (fun _ _ => (h ..).trans (k ..).symm)

lemma Reads.run (h : T.Reads X r) (p : Port A B) :
    T.Reads (S.run p X) (fun x y => r (p.get x) (p.get y)) := by
  obtain ⟨_,q,rfl,h⟩ := h
  exact ⟨_, _, T.run_tag .., fun _ _ => h ..⟩

lemma Reads.adjoin {Y : S.Flag B} {s} (h : T.Reads X r) (k : T.Reads Y s) :
    T.Reads (S.screen.adjoin X Y) (fun x y => r x.1 y.1 ∧ s x.2 y.2) := by
  obtain ⟨_,p,rfl,h⟩ := h
  obtain ⟨_,q,rfl,k⟩ := k
  exact ⟨_, _, (T.tag_prod ..).symm,

    fun _ _ => Prod.ext_iff.trans (and_congr (h ..) (k ..))⟩

lemma reads_zero (T : Thermal S) (A) : T.Reads (0 : S.Flag A) (fun _ _ => True) := by
  let p : Port (Lab.ofFinite Unit) A := {
    get := fun _ => ()
    put := fun x _ => x
    get_put := fun _ _ => rfl
    put_get := fun _ => rfl
    put_put := fun _ _ _ => rfl }
  let : Subsingleton (Lab.ofFinite Unit) := inferInstanceAs (Subsingleton Unit)
  exact ⟨_, p, (T.tag_trivial p 1).symm, fun _ _ => iff_true_intro rfl⟩

lemma reads_heat (T : Thermal S) (A) : T.Reads (T.heat A 1) Eq := by
  rw [← tag_refl]
  exact T.reads_tag _

@[simp] lemma walk_nil {r : Fin 0 → A → A → Prop} :
    T.Walk X r ↔ X = 0 := by rw [Walk]

lemma walk_succ {r : Fin (n+1) → A → A → Prop} :
    T.Walk X r ↔ ∃ F G, X = F+G ∧ T.Reads F (r 0) ∧ T.Walk G (r ∘ Fin.succ) := by rw [Walk]

namespace Walk
variable {u v : Fin n → A → A → Prop}

lemma congr (h : T.Walk X u) (e : ∀ i x y, u i x y ↔ v i x y) :
    T.Walk X v :=
  (show u = v by ext; exact e ..) ▸ h

lemma eq (h : T.Walk X u) (k : T.Walk Y u) : X = Y := by
  induction n generalizing X Y with
  | zero => exact (walk_nil.mp h).trans (walk_nil.mp k).symm
  | succ n ih =>
    obtain ⟨_,_,rfl,a,h⟩ := walk_succ.mp h
    obtain ⟨_,_,rfl,b,k⟩ := walk_succ.mp k
    rw [a.eq b, ih h k]

lemma eq_of (h : T.Walk X u) (k : T.Walk Y v) (e : ∀ i x y, u i x y ↔ v i x y) :
    X = Y :=
  (h.congr e).eq k

lemma run (h : T.Walk X u) (p : Port A B) :
    T.Walk (S.run p X) (fun i x y => u i (p.get x) (p.get y)) := by
  induction n generalizing X with
  | zero => simp [walk_nil.mp h]
  | succ n ih =>
    obtain ⟨_,_,rfl,a,h⟩ := walk_succ.mp h
    exact walk_succ.mpr ⟨_, _, S.run_add .., a.run p, ih h⟩

lemma run_congr (h : T.Walk X u) (p q : Port A B)
    (e : ∀ i x y, u i (p.get x) (p.get y) ↔ u i (q.get x) (q.get y)) :
    S.run p X = S.run q X :=
  (h.run p).eq_of (h.run q) e

lemma adjoin {Y : S.Flag B} {v} (h : T.Walk X u) (k : T.Walk Y v) :
    T.Walk (S.screen.adjoin X Y) (fun i x y => u i x.1 y.1 ∧ v i x.2 y.2) := by
  induction n generalizing X Y with
  | zero => simp [walk_nil.mp h, walk_nil.mp k]
  | succ n ih =>
    obtain ⟨_,_,rfl,a,h⟩ := walk_succ.mp h
    obtain ⟨_,_,rfl,b,k⟩ := walk_succ.mp k
    exact walk_succ.mpr ⟨_, _, S.screen.adjoin_add .., a.adjoin b, ih h k⟩

end Walk

lemma walk_zero (T : Thermal S) (A n) :
    T.Walk (0 : S.Flag A) (fun (_ : Fin n) _ _ => True) := by
  induction n with
  | zero => simp
  | succ n ih => exact walk_succ.mpr ⟨_, _, (zero_add _).symm, T.reads_zero _, ih⟩

lemma walk_heat (T : Thermal S) (A) (n : ℕ) :
    T.Walk (T.heat A n) (fun _ : Fin n => Eq) := by
  induction n with
  | zero => simp [T.zero]
  | succ n ih =>
    refine walk_succ.mpr ⟨_, _, ?_, T.reads_heat _, ih⟩
    rw [T.add, Nat.cast_succ, add_comm]

end Thermal

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
