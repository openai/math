module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Survey
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SnapFull
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Snap.SnapNet
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Curve

/-! Saturated snapshot curve ranks. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion Spindle Marker
open Matrix
open scoped Ac Space

set_option autoImplicit false

variable {n Λ : Type} [Fintype n] {T : Shifts Λ n}


variable [Fintype Λ] {C : Ac.{0}} [Abel C] [Measured C]

lemma pack_len {X Y : C} {I : Type} [Fintype I] (p : Pack X Y I) :
    len C Y = Fintype.card I * len C X := by
  rw [(len C).iso (p.iso (Pack.biproPack X I) (.refl _)), (len C).apply_bipro]
  simp

namespace Survey

variable {X : Λ → C}

/-- Return on investment saturates the total volume. -/
structure Full (S : ∀ l, Snap P (X l)) (q : Λ → ℤ) : Prop where
  pos (l : Λ) : 0 < q l
  valid (l : Λ) : (S l).Valid
  cap {I : Type} [Fintype I] (e : I → P) :
    cost S e ≤ ∑ l, q l * len C (X l)
  fill {I : Type} [Fintype I] (e : I → P)
      (m : ∀ l, Fin (q l).toNat → I) (hi : ∀ l, Function.Injective (red ∘ e ∘ m l)) :
    (∑ l, q l * len C (X l)) ≤ roi S e m

variable {I J : Type} {q : Λ → ℤ}

def Fat (q : Λ → ℤ) (e : I → P) :=
  ∀ l, ∃ m : Fin (q l).toNat → I, Function.Injective (red ∘ e ∘ m)

omit [Fintype Λ] in
lemma fat [Fintype I] {e : I → P} (he : Function.Injective (red ∘ e))
    (hq : ∀ l, q l ≤ Fintype.card I) :
    Fat q e := by
  intro l
  obtain ⟨m⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin (q l).toNat) (β:=I)
    (by simpa using Int.toNat_le.mpr (hq l))
  exact ⟨m,he.comp m.injective⟩

lemma exists_fat (q : Λ → ℤ) : ∃ (I : Type) (_ : Fintype I) (e : I → P), Fat q e := by
  let k := Finset.univ.sup (fun l => (q l).toNat)
  obtain ⟨e,he⟩ := distinct (Fin k)
  exact ⟨_,inferInstance,e, fat he (fun _ => by
    rw [Fintype.card_fin]
    exact Int.toNat_le.mp (Finset.le_sup (f:=fun l => (q l).toNat) (Finset.mem_univ _)))⟩

omit [Fintype Λ] in
lemma Fat.mono {e : I → P} {f : J → P} (h : Fat q e) (hf : Set.range e ⊆ Set.range f) :
    Fat q f := by
  choose r hr using fun i => hf ⟨i,rfl⟩
  intro l
  obtain ⟨m,hm⟩ := h l
  exact ⟨r ∘ m,by simpa [Function.comp_def,hr] using hm⟩

namespace Full

variable {S : ∀ l, Snap P (X l)} (h : Full S q)
variable [Fintype I] [Fintype J] {e : I → P}
include h

lemma solid (m : ∀ l, Fin (q l).toNat → I) (hi : ∀ l, Function.Injective (red ∘ e ∘ m l))
    (l) :
    rk ((S l).cut e) = q l * len C (X l) ∧
    ∀ y, (S l).vote e y → y ∘ m l = 0 → y = 0 := by
  let f l := (Col.copies _ _).lift fun j => (S l).val e (m l j)
  have ht l : (len C).rk (f l) ≤ q l * len C (X l) := by
    refine ((len C).rk_le_tgt _).trans ?_
    rw [pack_len (Col.copies _ _), Fintype.card_fin]
    have : ((q l).toNat : ℝ) = q l := by exact_mod_cast Int.toNat_of_nonneg (h.pos l).le
    rw [this]
  have hs l : (len C).rk (f l) ≤ rk ((S l).cut e) := (len C).rk_le_src _
  have et := Snap.spend ht (h.fill e m hi) l
  have es := Snap.spend hs ((h.cap e).trans (h.fill e m hi)) l
  refine ⟨es.symm.trans et, fun y hy hz => ?_⟩
  obtain ⟨w,rfl⟩ := ((S l).vote_iff ..).mp hy
  have hw : w = 0 := (len_faithful C).monic_of_rk es (Tape.pack_ext (Col.copies ..) (by
    intro j
    rw [Mor.map_zero,Mor.map_zero,← Mor.seq_apply, Pack.lift_proj]
    exact congrFun hz j))
  ext; simp [hw,Snap.read]

lemma rank (he : Fat q e) (l) : rk ((S l).cut e) = q l * len C (X l) := by
  choose m hm using he
  exact (h.solid m hm l).1

lemma chart (he : Fat q e) (l) : (S l).Chart e where
  full _ hf := ((h.rank he l).trans (h.rank (he.mono hf) l).symm).le
  read f r hr y hy hz := by
    subst e
    choose m hm using he
    exact (h.solid (e:=f) (fun l => r ∘ m l) hm l).2 y hy (by rw [←Function.comp_assoc,hz];rfl)

lemma separates (l) {y} (hy : (S l).good y) (hi : Function.Injective (red ∘ e))
    (hq : q l ≤ Fintype.card I) (hz : ∀ i, y (e i) = 0) : y = 0 := by
  funext s
  obtain ⟨K,_,b,hb⟩ := exists_fat q
  let a := Sum.elim e (Sum.elim b (fun _ : Unit => s))
  have mark (k) : ∃ m : Fin (q k).toNat → I ⊕ (K ⊕ Unit),
      Function.Injective (red ∘ a ∘ m) ∧ (l = k → y ∘ a ∘ m = 0) := by
    by_cases hk : l = k
    · subst k
      obtain ⟨m⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin (q l).toNat) (β:=I)
        (by simpa using Int.toNat_le.mpr hq)
      exact ⟨Sum.inl ∘ m,hi.comp m.injective, fun _ => funext fun _ => hz _⟩
    obtain ⟨m,hm⟩ := hb k
    exact ⟨Sum.inr ∘ Sum.inl ∘ m,hm,fun h => (hk h).elim⟩
  choose m hm hm' using mark
  exact congrFun ((h.solid m hm l).2 _ (hy a) (hm' l rfl)) (.inr (.inr ()))

theorem patch (l) :
    ∃ T : Tape P (X l), (∀ f, f ∈ T ↔ (S l).good f) ∧
      Perfect T (q l) ∧
      ∀ {J : Type} [Fintype J] (e : J → P), Fat q e →
        T.sample (Col.copies J (X l)) e = (S l).cut e := by
  obtain ⟨K,_,b,hb⟩ := exists_fat q
  obtain ⟨T,he,hT⟩ := (h.chart hb l).patch (h.valid l)
  rw [h.rank hb l] at he
  refine ⟨T,hT,?_,?_⟩
  · intro _ _ s hq hi
    have hr : T.Reads s := fun _ hf => h.separates l ((hT _).mp hf) hi hq.le
    exact hr.bijective (by rw [he,hq]; norm_cast)
  · exact fun s hs => Snap.sample_eq (fun _ => (hT _).mp)
      ((h.chart hs l).patch_reads (fun _ => (hT _).mp)) (by rw [h.rank hs,he])

end Full
end Survey

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
