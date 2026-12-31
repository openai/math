module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.ProjectionOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Packet

import OAI.NumberTheory.Langlands.WeilSeparation
import OAI.NumberTheory.Langlands.FRep.Char

/-!
# Separation of packet terms

At any place, if we have equations for all Artin twists,
they suffice since the global conjugacy class determines
the place and local conjugacy class (at nonzero degree).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X Y : FRep (QpBar p) (AbsGal F)} {P Q : Param (ZF K e)}

attribute [local instance] inflateRule

section Sums

variable {I : Type} [Fintype I]

/-- Once one fiber has been isolated, its common value must vanish. -/
private lemma isolated (c : I → ℂ) (h : ∑ j, c j = 0) (i : I)
    (hi : ∀ j, c j = 0 ∨ c j = c i) :
    c i = 0 := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun j => c j = c i) (fun j _ hj => (hi j).resolve_left hj),
    Finset.sum_congr rfl (fun _ h => (Finset.mem_filter.mp h).2), Finset.sum_const,
    nsmul_eq_mul, mul_eq_zero] at h
  exact h.resolve_left (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i, by simp⟩).ne')

private lemma separate (B : (I → ℂ) → Prop) (h1 : B 1)
    (hm : ∀ {b b'}, B b → B b' → B (b*b'))
    (i : I) (r : I → Prop)
    (hd : ∀ j, ¬r j → ∃ b, B b ∧ b j ≠ b i)
    (hb : ∀ b, B b → ∀ j, r j → b j = b i)
    (s : Finset I) (c : I → ℂ)
    (hc : ∀ j, r j → c j = c i)
    (h : ∀ b, B b → ∑ j, c j * b j = 0)
    (hs : ∀ j, ¬r j → j ∉ s → c j = 0) :
    c i = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty =>
    refine isolated c (by simpa using h 1 h1) i (fun j => ?_)
    exact by_cases (fun hj => .inr (hc j hj)) (fun hj => .inl (hs j hj (by simp)))
  | @insert k s _ ih =>
    by_cases hk : r k
    · refine ih c hc h (fun j hj hj' => hs j hj ?_)
      have : j ≠ k := by rintro rfl; exact hj hk
      simp [this, hj']
    obtain ⟨b, hb', hb''⟩ := hd k hk
    refine (mul_eq_zero.mp (ih (fun j => c j * (b j - b k)) ?_ ?_ ?_)).resolve_right
      (sub_ne_zero.mpr hb''.symm)
    · intro j hj; rw [hc j hj, hb b hb' j hj]
    · intro d hd'
      calc
        ∑ j, c j * (b j - b k) * d j =
            ∑ j, (c j * (b * d) j - c j * d j * b k) :=
          Finset.sum_congr rfl (fun j _ => by rw [Pi.mul_apply]; ring)
        _ = 0 := by
          rw [Finset.sum_sub_distrib, h _ (hm hb' hd'), ← Finset.sum_mul, h _ hd'];simp
    · intro j hj hj'
      by_cases e : j = k
      · simp [e]
      · rw [hs j hj (by simp [e, hj']), zero_mul]

end Sums

variable {E : Type} [Field E] [NumberField E] {e' : ClosureHom ℚ E}
  {a : MotionArc K e' e} {y : WeilProbe E}

lemma detect [PacketRule K] (a : MotionArc K e' e) {w : FinPlace F}
    (h : ∀ y : WeilProbe E, y.place = w.restrict a.f.base →
      ∀ t : WeilPacket a y, ∀ i, (t.x i).gap ι X P = 0) : WeilTrace ι X P w := by
  intro g hg
  let x : WeilProbe F := ⟨w, g, hg⟩
  obtain ⟨y, t, i, hi⟩ := PacketRule.cover a x
  suffices x.gap ι X P = 0 from sub_eq_zero.mp this
  rw [← hi]
  exact h y (by rw [← t.over i, hi]) t i

omit [NumberField F] in
lemma gal_char_conj {x x' : AbsGal F} (h : IsConj x x') :
    X.char x = X.char x' := by
  obtain ⟨_, rfl⟩ := isConj_iff.mp h
  rw [FRep.char_conj]

lemma gap_conj {x x' : WeilProbe F} (h : IsConj x.gal x'.gal) :
    x.gap ι X P = x'.gap ι X P := by
  rw [WeilProbe.gap, WeilProbe.gap, gal_char_conj h]
  congr 1
  obtain ⟨v, g, hg⟩ := x
  obtain ⟨v', g', hg'⟩ := x'
  rw [WeilProbe.gal, WeilProbe.gal] at h
  obtain rfl : v = v' := FinPlace.eq_of_isConj_loc hg.ne h
  obtain ⟨_, rfl⟩ := isConj_iff.mp (FinPlace.isConj_of_isConj_loc hg.ne h)
  exact (Param.char_conj ..).symm

class ArtSep : Prop where
  separates {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (_ι : QpBar p ≃+* ℂ)
    {x y : AbsGal F} : ¬IsConj x y →
    ∃ X : FRep (QpBar p) (AbsGal F), X.OpenKer ∧ X.Semisimple ∧ X.char x ≠ X.char y

lemma artin_terms [ArtSep] [TensorSS] (t : WeilPacket a y)
    (h : ∀ Y : FRep (QpBar p) (AbsGal F), Y.OpenKer → Y.Semisimple →
      ∑ i, (t.x i).gap ι X P * ι (Y.char (t.x i).gal) = 0)
    (i) : (t.x i).gap ι X P = 0 := by
  refine separate (fun b => ∃ Y : FRep (QpBar p) (AbsGal F), Y.OpenKer ∧ Y.Semisimple ∧
      b = fun j => ι (Y.char (t.x j).gal)) ?_ ?_
    i (fun j => IsConj (t.x j).gal (t.x i).gal) ?_ ?_
    Finset.univ (fun j => (t.x j).gap ι X P) (fun _ => gap_conj) ?_ (by simp)
  · exact ⟨1, FRep.openKer_one, FRep.semisimple_one, by ext; simp⟩
  · rintro _ _ ⟨Y, hY, hs, rfl⟩ ⟨Z, hZ, hs', rfl⟩
    exact ⟨_, hY.tensor hZ, TensorSS.tensor hs hs', by ext; simp⟩
  · intro j hj
    obtain ⟨Y, hY, hs, hne⟩ := ArtSep.separates ι hj
    exact ⟨_, ⟨Y, hY, hs, rfl⟩, ι.injective.ne hne⟩
  · rintro _ ⟨_, _, _, rfl⟩ j hj
    exact congrArg ι (gal_char_conj hj)
  · rintro _ ⟨Y, hY, hs, rfl⟩
    exact h Y hY hs

namespace Selection
variable [PeriodRings] {w : ℤ}

variable (K e ι w) in
/-- Trace identity for all projections of given weight at given place. -/
def At (v : FinPlace F) : Prop :=
  ∀ {X P}, Projected ι w X (P : Param (ZF K e)) → WeilTrace ι X P v

variable [TensorSS] [GeoAPI] [IndGeomAPI] [IndFrobAPI]
  [SatakeAPI K]  [AdjAPI K]
  [ArtGeo] [ArtSep] [PacketRule K] [LocCompatible K]

lemma At.descend (a : MotionArc K e' e) {v : FinPlace F}
    (h : At K e' ι w (v.restrict a.f.base)) :
    At K e ι w v := by
  intro X P hX
  apply detect a
  intro y hy t
  rw [← hy] at h
  refine artin_terms t (fun Y ho hs =>
    t.sum_twist (fun _ _ => weilTrace_artin (aut_artin K e ι ho)) ?_)
  exact h ((hX.mul (Test.artin ho hs)).ind a)

end Selection
end OAI.NumberTheory.Langlands.GaloisReciprocity
