module

public import OAI.NumberTheory.Langlands.PPTerm.Term
public import OAI.NumberTheory.Langlands.PPHom
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic
import OAI.NumberTheory.Langlands.RepresentLaws

/-!
# Identity transfer criterion

To check representability (Sound), it suffices to check each inclusion between
terms that holds in all representable systems. Consequently surjective
homomorphisms preserve representability.
-/

namespace OAI.NumberTheory.Langlands.RawPP

open scoped Ac

universe u

variable {C : Ac.{u}} {S T : RawPP C}

@[expose] public def Valid (S : RawPP C) : Prop :=
  ∀ {V : C → Type u} {X} (s t : PPTerm V X),
    (∀ (T : PP C) (e : ∀ {Y}, V Y → T.pred Y), s.eval e ≤ t.eval e) →
    ∀ e : ∀ {Y}, V Y → S.pred Y, s.eval e ≤ t.eval e

public theorem Sound.valid (hs : S.Sound) : S.Valid :=
  fun _ _ h e => h ⟨S,hs⟩ e

namespace Valid

variable (hv : S.Valid) {X : C}
include hv

theorem le (s t : PPTerm S.pred X)
    (h : ∀ (T : PP C) (e : ∀ {Y}, S.pred Y → T.pred Y), s.eval e ≤ t.eval e) :
    s.eval (S := S) id ≤ t.eval id :=
  hv s t h id

theorem eq (s t : PPTerm S.pred X)
    (h : ∀ (T : PP C) (e : ∀ {Y}, S.pred Y → T.pred Y), s.eval e = t.eval e) :
    s.eval (S := S) id = t.eval id :=
  le_antisymm (hv.le s t (fun _ _ => (h ..).le)) (hv.le t s (fun _ _ => (h ..).ge))

theorem laws : S.Laws where
  adj f p q := by
    constructor
    · intro h
      rw [← sup_eq_right.mpr h]
      simpa using hv.le (.var p) (.pre f (.sup (.map f (.var p)) (.var q))) (fun T _ => by
        simp only [PPTerm.eval]
        exact (T.laws.adj ..).mp le_sup_left)
    · intro h
      rw [← inf_eq_left.mpr h]
      simpa using hv.le (.map f (.inf (.var p) (.pre f (.var q)))) (.var q) (fun T _ => by
        simp only [PPTerm.eval]
        exact (T.laws.adj ..).mpr inf_le_right)
  id {X} p := by
    simpa using hv.eq (.map (aid X) (.var p)) (.var p)
      (fun T _ => by simp only [PPTerm.eval, T.laws.id])

  seq f g p := by
    simpa using hv.eq (.map (f ≫ₐ g) (.var p)) (.map g (.map f (.var p)))
      (fun T _ => by simp only [PPTerm.eval, T.laws.seq])
  zero {X Y} p := by
    simpa using hv.eq (.map (0 : Mor X Y) (.var p)) .bot
      (fun T _ => by simp only [PPTerm.eval, T.laws.zero])
  sub f g p := by
    simpa using hv.le (.map (f - g) (.var p)) (.sup (.map f (.var p)) (.map g (.var p)))
      (fun T _ => by simp only [PPTerm.eval]; exact T.laws.sub ..)
  lift a f p q := by
    simpa using hv.le (.inf (.var p) (.pre a (.map f (.var q))))
      (.map bip.fst (.inf (.inf (.pre bip.fst (.var p)) (.pre bip.snd (.var q)))
        (.pre (bip.snd ≫ₐ f - bip.fst ≫ₐ a) .bot)))
      (fun T _ => by simp only [PPTerm.eval]; exact T.laws.lift ..)

public theorem sound : S.Sound := hv.laws.sound

end Valid

public theorem sound_iff_valid : S.Sound ↔ S.Valid :=
  ⟨Sound.valid, Valid.sound⟩

public theorem Hom.sound_of_surjective (h : S.Hom T)
    (hh : ∀ {X}, Function.Surjective (h.app (X := X))) (hs : S.Sound) :
    T.Sound := by
  apply Valid.sound
  intro V X s t hst e
  let d : ∀ {Y}, V Y → S.pred Y := fun x => (hh (e x)).choose
  have go {Y} (r : PPTerm V Y) : h (r.eval d) = r.eval e := by
    induction r with
    | var x => simpa only [PPTerm.eval] using (hh (e x)).choose_spec
    | _ => simp [*]
  rw [← go, ← go]
  exact h.mono (hst ⟨S,hs⟩ d)

end OAI.NumberTheory.Langlands.RawPP
