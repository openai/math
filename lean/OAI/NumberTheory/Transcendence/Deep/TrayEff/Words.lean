module

public import OAI.NumberTheory.Transcendence.Deep.TrayEff.API
public import OAI.NumberTheory.Transcendence.Deep.Tray.UnitsLog
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.WordsEff

/-!
# Reading back differential forms

Over a units-log piece, a degree-n U cochain can be effectively converted to
a degree-n differential form for evaluation in generic de Rham complexes.
This only uses the degree-zero residue, and does not require coordinates or
any effectivity of the generic stalks themselves.

* `EffectiveU.words`, `EffectiveU.basicWords`: such a conversion.
* Two assembly prerequisites: `EffectiveU`; `UWords` (noneffective
  presentation result).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open Tray

class UWords : Prop where
  words (R : Type) [CommRing R] (P : PLRing.{0,0}) (L : ℕ∞)
    (f : (basic R).res.Hom P) (hp : ∀ m, IsUnit (P.α m))
    (i : ℤ) (x : (basic R).U L f) (hx : x ∈ ((basic R).U L f).deg i) :
    let T := (basic R).U L f
    ∃ l : DWords T.deg0,
      l.Deg i ∧ l.eval (fun x : T.deg0 => (x : T)) (fun x => T.d x) = x

namespace EffectiveU

variable {P : PLRing.{0,0}} {T : Tray.{0}}

/-- This expression will work for evaluating x in de Rham complexes.
Here r is the residue map. -/
@[expose] def Reads (r : P.Hom T.res) (x : T) (l : DWords P.A) : Prop :=
  ∀ (S : Tray.{0}) (φ : T.Hom S), S.J = ⊥ → ∀ t : P.A → S.deg0,
    (∀ a, φ.res.ring (r.ring a) = S.red0 (t a)) →
    φ.f x = l.eval (fun a => (t a : S)) (fun a => S.d (t a))

section
variable (r : P.Hom T.res)

abbrev PairOver : Type := {a : T.deg0 × P.A // T.red0 a.1 = r.ring a.2}

lemma reads_pair (l : DWords (PairOver r)) :
    Reads r (l.eval (fun a => (a.val.1 : T)) (fun a => T.d a.val.1))
      (l.subst (fun a => a.val.2)) := by
  intro S φ h t e
  have c (a : PairOver r) : φ.f a.val.1 = (t a.val.2 : S) :=
    congrArg GA.Piece.val ((S.red_isIso h).ring_bijective.injective
      (show S.red0 (φ.f0 _) = _ by rw [← φ.res_red_ring, a.property, e]))
  rw [DWords.map_eval, DWords.eval_subst]
  simp only [φ.map_d, c]

end

section
variable {R : Type} [CommRing R]
variable (L : ℕ∞) (f : (basic R).res.Hom P)

local notation "T₀" => U (basic R) L f

private lemma exists_words_pair [UWords] (hp : ∀ m, IsUnit (P.α m))
    (i : ℤ) (x : T₀) (hx : x ∈ (T₀).deg i) :
    ∃ l : DWords (PairOver (U.residue L f)),
      l.Deg i ∧ l.eval (fun a => (a.val.1 : T₀)) (fun a => (T₀).d a.val.1) = x := by
  obtain ⟨k, d, e⟩ := UWords.words R P L f hp i x hx
  choose s hs using U.residue_ring_surjective_units L f hp
  let g (a : (T₀).deg0) : PairOver (U.residue L f) :=
    ⟨(a, s ((T₀).red0 a)), (hs _).symm⟩
  exact ⟨k.subst g, d.subst _, (DWords.eval_subst ..).trans e⟩

end

/-- Produce a differential form for evaluation. -/
theorem words [EffectiveU] [UWords] :
    Can (ALL (R : Type) [CommRing R] [ERep R]
        (P : PLRing.{0,0}) [ERep P.A] [ERep P.M]
        (L : ℕ∞) (f : (basic R).res.Hom P)
        (_ : ∀ m, IsUnit (P.α m)),
      uData L f ⟶ₑ
      INPUT (i : ℤ) (x : (basic R).U L f), ALL _ : x ∈ ((basic R).U L f).deg i,
      FIND l : DWords P.A, l.Deg i ∧ Reads (U.residue L f) x l) := by
  eff_intro' R P L f hp i x hx
  eff_have := univ R P L f
  · eff
  eff_have : enumerate (PairOver (U.residue L f))
  · eff_apply can_enum_subtype
    · eff
    · eff_intro y
      rw [← U.red_x, red_eq, Frame.mem_J]
      eff
  eff_obtain l hl := can_search _ _ (exists_words_pair L f hp i x hx)
  · eff
  · eff
  eff_use l.subst (fun a => a.val.2)
  · eff
  · exact ⟨hl.1.subst _, hl.2 ▸ reads_pair _ l⟩

/-- In PDBase notation. -/
theorem basicWords [EffectiveU] [UWords] :
    Can (ALL (R : Type) [CommRing R] [ERep R]
        (P : PLRing.{0,0}) [ERep P.A] [ERep P.M]
        (c : (Prelog.units R).bundle.Hom P) (hc : (PDBase.basic R).Valid c)
        (_ : ∀ m, IsUnit (P.α m)),
      enumRing R ⟶ₑ plData P ⟶ₑ getE ⇑c.ring ⟶ₑ
      INPUT (L : ℕ∞) (i : ℤ) (x : hc.univ L), ALL _ : x ∈ (hc.univ L).deg i,
      FIND l : DWords P.A, l.Deg i ∧ Reads (hc.residue L) x l) := by
  eff_intro' R P c hc hp L i x hx
  eff_apply words R P L hc.boundary hp i x hx
  · eff_apply inputs R P c hc L <;> eff
  · eff
  · eff

end EffectiveU
end OAI.NumberTheory.Transcendence.Effective
