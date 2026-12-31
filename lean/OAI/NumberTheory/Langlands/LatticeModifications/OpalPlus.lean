module

public import OAI.NumberTheory.Langlands.LatticeModifications.Backdrop.Opals.OpalMove

/-!
# Matched torch columns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Supply PIT Emission Filter

namespace Costume.Tour
variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script} {I : Type} {T : Theme I}
  {x : Costume E S} {v : x.View}
  {y : Yearly E T} {w : ∀ i, (y i).View}
  (g : x.Tour v y w) (U : UFrame I)
variable {a : S.Record} {b : T.Records}
variable [Serre.Available.{0}]
variable {g U} {φ : Foot ((x.year v).rod a) U ((y.years w).rod b)}

lemma Ticket.torch_range (h : g.Ticket φ)
    (r : x.Treasury) (t : y.Treasuries)
    (c : ℚ) (k : Bool) (A : Tokens) (ha : A ⊆ a.tray.kit.tokens) (pa : A.Plain)
    (ok : φ.lens.Pas (φ.src.cross _) (φ.src.cross _)
      (r.soak a.tray c A) (fun i => (t i).soak a.tray c A)) :
    ∃ X X', ∃ s : φ.lens.Cross X X', ∃ f f', φ.lens.Rel s (φ.grade.v (deg A)) f f' ∧
      (r.torch v).cut a c k A = ((x.eye v).map f).range ∧
      ∀ᶠ i in U.f,
        ((t i).torch (w i)).cut (b i) c k A = (((y i).eye (w i)).map (f' i)).range := by
  cases k
  case true =>
    refine ⟨_,_,φ.grade.v (deg A),_,_,φ.lens.rel_zero _ _, ?_, .of_forall fun i => ?_⟩
    all_goals rw [Bench.Eye.map_zero,Mor.range_zero]; rfl
  by_cases n : c = 0
  · subst c
    refine ⟨_,_,_,_,_,φ.lens.rel_aid _, ?_, .of_forall fun i => ?_⟩
    all_goals erw [Bench.Eye.map_aid,Mor.range_aid]; rfl
  simp only [Treasury.torch, Bool.false_eq_true, ↓reduceIte, ite_eq_right n]
  refine ⟨_,_,_,_,_,(ok.seq (h.bill ha pa)).rel,rfl, ?_⟩
  filter_upwards [h.admits.reaches] with i hi
  change _ = (((y i).eye (w i)).eval.map ((t i).soak a.tray c A ≫ₐ
    (y i).billAt (b i) a.tray A)).range
  rw [hi.2,billAt_self]
  rfl

end Costume.Tour

namespace Backdrop.Opals

open scoped Ac
open Supply PIT Emission Filter

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {W : WireSys B.N}
variable {g : Foundry B S} {s : g.Shop} {x : Tailor W}
  {I : Type} {U : UFrame I} {W' : I → WireSys B.N} {y : ∀ i, Tailor (W' i)}
  {v : x.a.View} {v' : ∀ i, (y i).a.View}
  {o : B.Opals S W} {p : ∀ i, B.Opals S (W' i)}
  {t : (x.actor s).Tour v (T := fun i => B.script S (W' i)) (fun i => (y i).actor s) v'}
  {j : W.Junction W'}

variable [Serre.Available.{0}]
  {r : (B.script S W).Record}
  {r' : Theme.Records (fun i => B.script S (W' i))}
  {φ : Foot (((x.actor s).year v).rod r) U
    ((Costume.Yearly.years (T := fun i => B.script S (W' i)) (fun i => (y i).actor s) v').rod r')}
  (k : s.Official)
  (d : x.Conductive) (a : (x.actor s).Staffed)
  (e : ∀ᶠ i in U.f, (y i).Conductive ∧ ((y i).actor s).Staffed)
  (h : j.Valid U) (l : Covers t j) (z : o.Through j p)
  (lucky : t.Ticket φ)
include k d a e h l z lucky

theorem twinkle_range (c : ℚ) (n : Bool) (A : Tokens) (ha : A ⊆ r.tray.kit.tokens)
    (pa : A.Plain) :
    ∃ X X', ∃ b : φ.lens.Cross X X', ∃ f f', φ.lens.Rel b (φ.grade.v (deg A)) f f' ∧
      ((o.treasury s x).torch v).cut r c n A = ((x.a.eye v).map f).range ∧
      ∀ᶠ i in U.f,
        (((p i).treasury s (y i)).torch (v' i)).cut (r' i) c n A =
          (((y i).a.eye (v' i)).map (f' i)).range :=
  lucky.torch_range _ (fun i => (p i).treasury s (y i)) c n A ha pa
    (matches_peg k d a e h l z lucky c _)

end Backdrop.Opals
end OAI.NumberTheory.Langlands.LatticeModifications
