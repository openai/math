module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Braid
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.String.Mood
import OAI.NumberTheory.Langlands.LatticeModifications.TagsColumns

/-! # Terminal degree and bounds along a braid -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt

section
variable {p : ℕ} [Fact p.Prime]
  {K : Type} [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]
  {n : ℕ} {E : Type}
  {x y x' y' : Coset n E (WittVector p (unitBall K)) (Frame p K)}
  {s : Step n E} {t : (Frame p K)ˣ}

lemma Step.Modifies.degree_eq_iff (h : s.Modifies t x y) (h' : s.Modifies t x' y') :
    x.red.degreeAt = x'.red.degreeAt ↔ y.red.degreeAt = y'.red.degreeAt := by
  obtain ⟨g,rfl,rfl⟩ := h
  obtain ⟨g',rfl,rfl⟩ := h'
  rw [funext_iff,funext_iff]
  apply forall_congr'
  intro e
  simp only [Coset.red_mk,Coset.degreeAt_mk,map_mul,Pi.mul_apply,Residual.degree_mul,
    add_left_inj]

end

namespace FieldSetup.Scope.Quake

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {q r : l.Quake} {s t : Bool} {i : S.Leg}

lemma Ident.tip {x : q.String s} {y : r.String t} (h : Ident x y) :
    x.lat (Fin.last _) = y.lat (Fin.last _) :=
  h.lat _ _ (word_length_eq ..)

lemma Compat.tip {x : q.String false} {y : q.String true} (h : q.Compat x y) :
    x.lat (Fin.last _) = y.lat (Fin.last _) := by
  apply twist_injective q false
  have hh := h.2 0 0 (by simp)
  rw [x.start,y.start] at hh
  exact hh

lemma Pair.tip (x : q.Pair) (s t) :
    (x.string s).lat (Fin.last _) = (x.string t).lat (Fin.last _) := by
  cases s <;> cases t
  · rfl
  · exact x.compat.tip
  · exact x.compat.tip.symm
  · rfl

lemma Complete.tip (h : Complete q) (x : q.String s) (t) :
    x.lat (Fin.last _) = (h.through s t x).lat (Fin.last _) := by
  obtain ⟨z,g,k⟩ := h.pairing s t x
  rw [← k,← g]
  exact z.tip ..

namespace Rotate

lemma coords (h : Rotate i q s r t) :
    ((q.arr s).legEquiv.symm i).succ = Fin.last _ ∧
      ((r.arr t).legEquiv.symm i).castSucc = 0 := by
  classical
  obtain ⟨m,ea,eb⟩ := h.shape.order
  change (q.arr s).order = _ at ea
  change (r.arr t).order = _ at eb
  have hz : i ∉ m := (List.nodup_cons.mp (eb ▸ (r.arr t).nodup)).1
  constructor
  · rw [Fin.ext_iff,Fin.val_succ,Fin.val_last,← Arrangement.idxOf_eq,
      (q.arr s).length_profile,ea]
    simp [List.idxOf_append_of_notMem hz]
  · rw [Fin.ext_iff,Fin.val_castSucc,Fin.val_zero,← Arrangement.idxOf_eq,eb]
    simp

lemma tip (h : Rotate i q s r t) {x : q.String s} {y : r.String t} (k : Rolls i x y) :
    inlet x i = y.lat (Fin.last _) := by
  have hh := k.prev_i
  rw [inlet,h.coords.2,y.start] at hh
  exact twist_injective q s hh.symm

lemma tip_modifies (h : Rotate i q s r t) (x : q.String s) :
    (q.shape.step i).Modifies (q.tag (.inl i)).z
      ((h.equiv x).lat (Fin.last _)) (x.lat (Fin.last _)) := by
  rw [← h.tip (h.rolls_equiv x)]
  have hh := x.leg ((q.arr s).legEquiv.symm i)
  change (((q.arr s).profile.word.get _).Modifies (q.tag (.inl ((q.arr s).legEquiv _))).z ..) at hh
  rw [(q.arr s).word_get,(q.arr s).legEquiv.apply_symm_apply,h.coords.1] at hh
  exact hh

end Rotate

variable {f : q.String s ≃ r.String t} {c : ℝ} {n : ℕ}

lemma Strand.bounded (h : Strand c f) {x : q.String s} {m}
    (hx : x.Bounded m) : (f x).Bounded (m+1) := by
  unfold Tags.String.Bounded at hx ⊢
  cases h with
  | same h =>
      rw [← (h.ident_equiv x).tip]
      exact hx.weaken (by omega)
  | cross _ hc =>
      rw [← hc.tip x]
      exact hx.weaken (by omega)
  | forward h => exact (h.tip_modifies x).rev.bounded hx
  | backward h =>
      have hh := h.tip_modifies (h.equiv.symm x)
      rw [Equiv.apply_symm_apply] at hh
      exact hh.bounded hx

lemma Strand.mood (h : Strand c f) {x y : q.String s} :
    x.mood = y.mood ↔ (f x).mood = (f y).mood := by
  unfold Tags.String.mood
  cases h with
  | same h => rw [(h.ident_equiv x).tip,(h.ident_equiv y).tip]
  | cross _ hc => rw [← hc.tip x,← hc.tip y]
  | forward h => exact ((h.tip_modifies x).degree_eq_iff (h.tip_modifies y)).symm
  | backward h =>
      simpa only [Equiv.apply_symm_apply] using
        (h.tip_modifies (h.equiv.symm x)).degree_eq_iff (h.tip_modifies (h.equiv.symm y))

lemma Braid.bounded (h : Braid c n f) {x : q.String s} {m}
    (hx : x.Bounded m) : (f x).Bounded (m+n) := by
  induction h generalizing m with
  | nil => simpa using hx
  | cons h _ ih =>
      exact (ih (h.bounded hx)).weaken (by omega)

lemma Braid.mood (h : Braid c n f) {x y : q.String s} :
    x.mood = y.mood ↔ (f x).mood = (f y).mood := by
  induction h with
  | nil => rfl
  | cons h _ ih => exact h.mood.trans ih
