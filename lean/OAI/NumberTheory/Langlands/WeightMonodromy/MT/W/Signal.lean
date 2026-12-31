module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Edge

/-!
# Signals

Sheet families and their low-precision representatives. The only
consistency required is `Rises` from node A to node D eventually in
A then D. This is convenient when preserving the structure through
constructions that require enlargement of nodes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Analysis.Langlands.Square Filter

variable {p : ℕ} [Fact p.Prime] {B : Bank} {l : ℕ}

abbrev Family (B : Bank) (p : ℕ) [Fact p.Prime] (l : ℕ) :=
  ∀ A : Node p, Plate B A l

variable [Basis B]

structure Signal (H : Hub B p) (f : Fin l → Image) (W : Family B p l) : Prop where
  sheet : ∀ᶠ A in big p, Sheet H A f (W A)
  rises : ∀ᶠ A in big p, ∀ᶠ D in big p, ∀ e : Edge A D, Rises e (W A) (W D)

structure Hears (H : Hub B p) (f : Fin l → Image) (W : Family B p l)
    (A : Node p) (P : Plate B A l) : Prop where
  sheet : Sheet H A f P
  rises : ∀ᶠ D in big p, ∀ e : Edge A D, Rises e P (W D)
  falls : ∀ᶠ D in big p, ∀ e : Edge A D, Falls e P (W D)

variable {H : Hub B p} {f g : Fin l → Image} {U V : Family B p l} {A D : Node p}
    {P Q : Plate B A l}

lemma Signal.congr (s : Signal H f U) (k : ∀ i, f i =ᵐ[rays] g i) :
    Signal H g U :=
  ⟨s.sheet.mono fun _ h => h.congr k,s.rises⟩

lemma Signal.hears (s : Signal H f U) :
    ∀ᶠ A in big p, Hears H f U A (U A) := by
  filter_upwards [s.sheet,s.rises] with _ h k
  refine ⟨h,k,?_⟩
  filter_upwards [s.sheet,k] with _ i j e
  exact (j e).falls h i

lemma Hears.mono (hp : Hears H f U A P) (hq : Hears H g V A Q)
    (le : ∀ᶠ D in big p, U D ≤ V D) : P ≤ Q := by
  obtain ⟨_,e,i,j,k⟩ := ((ev_edge A).and (hp.falls.and (hq.rises.and le))).exists
  exact (j e).reflect (i e) hq.sheet.floor k

lemma Hears.eq (hp : Hears H f U A P) (hq : Hears H g V A Q)
    (eq : ∀ᶠ D in big p, U D = V D) : P = Q :=
  (hp.mono hq (eq.mono fun _ => le_of_eq)).antisymm (hq.mono hp (eq.mono fun _ => ge_of_eq))

lemma Hears.edge {P' : Plate B D l}
    (hp : Hears H f U A P) (hd : Hears H f U D P') (e : Edge A D) :
    Rises e P P' := by
  obtain ⟨_,j,u,d⟩ := ((ev_edge D).and (hp.rises.and hd.falls)).exists
  intro M _ _ hx hy h
  obtain ⟨_,hz,k⟩ := hy.lift j
  exact d j M hy (u (e.trans j) M hx hz (fun i => (h i).trans (k i))) k

lemma Signal.descend (s : Signal H f U) (hf : ∀ i, OFit .base A.s (f i))
    (hk : ∀ᶠ D in big p, ∀ e : Edge A D, Kills e (U D)) :
    ∃ P, Hears H f U A P := by
  obtain ⟨D,h,e,k⟩ := (s.hears.and ((ev_edge A).and hk)).exists
  obtain ⟨P,hp,u,-⟩ := (k e).descend h.sheet hf
  have hr : ∀ᶠ E in big p, ∀ j : Edge A E, Rises j P (U E) := by
    filter_upwards [s.sheet,ev_edge D,h.rises,hk] with E hE t r k j
    obtain ⟨Q,hq,u',d⟩ := (k j).descend hE hf
    have le : Q ≤ P := le_by fun M _ hx => by
      have sx := hx.mono hp.floor
      obtain ⟨_,hy,i⟩ := Safe.lift sx e
      obtain ⟨_,hz,k⟩ := hy.lift t
      exact d M sx (r t M (u M hx hy i) hz k) (fun a => (i a).trans (k a))
    rw [← hq.eq hp le]
    exact u'
  refine ⟨_,hp,hr,?_⟩
  filter_upwards [s.sheet,hr] with _ i j e
  exact (j e).falls hp i

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
