module

public import OAI.NumberTheory.Langlands.LatticeModifications.VendorTicket
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Feeds
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ShiftChains
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Trivial

/-!
# Moving tours
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Costume

open scoped Ac

open Emission PIT Filter

variable {K : Ac.{0}} [Tensor K] {E : Costumer K}
variable {I J : Type} {U : UFrame I} {V : UFrame J} {S : Theme I} {T : Theme J}

abbrev Yearly.replay (y : Yearly E S) (ρ : J → I) : Yearly E (S.pull ρ) :=
  fun j => y (ρ j)

@[instance_reducible]
def shift [Serre.Available.{0}]
    {x : Yearly E S} {y : Yearly E T} {v : ∀ i, (x i).View} {w : ∀ j, (y j).View}
    (b : U.Branch V) (g : ∀ i, (x i).Tour (v i) y w) :
    Shift (x.years v) b (y.years w) :=
  ⟨fun i => (g i).coil _⟩

namespace Tour

variable {R : Script} {x : Costume E R} {v v' : x.View}
  {y : Yearly E S} {w : ∀ i, (y i).View} {g : x.Tour v y w}

section replay
variable (ρ : J → I) {w' : ∀ j, (y (ρ j)).View}

def Flows (g : x.Tour v y w) (g' : x.Tour v' (y.replay ρ) w') : Prop :=
  ∀ (X Y : K) (f : x.Msg X Y) h, g.Follows f h → g'.Follows f (fun j => h (ρ j))

variable {ρ} [Serre.Available.{0}]
variable {g' : x.Tour v' (y.replay ρ) w'} {m : R.Record} {n : S.Records}
  {F : Foot ((x.year v).rod m) U ((y.years w).rod n)}
  {F' : Foot ((x.year v').rod m) V (((y.replay ρ).years w').rod (n.pull ρ))}

theorem Flows.sail (h : g.Flows ρ g') (s : g.Ticket F) (t : g'.Ticket F')
    {c d f p k} (z : F.Sail c d f p k) :
    F'.Sail c d f (fun j => p (ρ j)) (fun j => k (ρ j)) :=
  (t.sail_iff ..).mpr (h _ _ _ _ ((s.sail_iff ..).mp z))

theorem Flows.peg (h : g.Flows ρ g') (s : g.Ticket F) (t : g'.Ticket F')
    {c f p k} (z : F.Peg c f p k) :
    F'.Peg c f (fun j => p (ρ j)) (fun j => k (ρ j)) :=
  (t.peg_iff ..).mpr (h _ _ _ _ ((s.peg_iff ..).mp z))

theorem Printed.feeds {g' : x.Tour v (y.replay ρ) (fun j => w (ρ j))}
    (a : g.Printed U) (a' : g'.Printed V)
    (r : ∀ u p q, g.reel.rel u p q → g'.reel.rel u p (fun j => q (ρ j)))
    (h : g.Flows ρ g') : (g.coil U).Feeds ρ (g'.coil V) where
  reel := r
  foot m n e e' _ _ _ _ _ := h.sail (a.ticket m n e) (a'.ticket m _ e')

end replay

variable [Serre.Available.{0}]

theorem Printed.chains {D : UFrame I} {b : U.Branch V}
    {z : Yearly E T} {u : ∀ j, (z j).View}
    {g' : ∀ i, (y i).Tour (w i) z u} {k : x.Tour v z u}
    (a : g.Printed D) (a' : ∀ᶠ i in D.f, (g' i).Printed (b.over i))
    (d : k.Printed (b.after D))
    (r : ∀ t p q s, g.reel.rel t p q → (∀ᶠ i in D.f, (g' i).reel.rel t (q i) s) →
      k.reel.rel t p s)
    (h : ∀ X Y (f : x.Msg X Y) m n, g.Follows f m → (∀ᶠ i in D.f, (g' i).Follows (m i) n) →
      k.Follows f n) :
    (g.coil D).Chains (shift b g') (k.coil (b.after D)) where
  reel := r
  foot m n o e e' := by
    intro c w f p q s r t h₁ h₂
    have T := a.ticket m n e
    refine ((d.ticket m o e').sail_iff ..).mpr (h _ _ _ _ _ ((T.sail_iff ..).mp h₁) ?_)
    filter_upwards [a',h₂,T.admits.reaches] with i hi hj hk
    obtain ⟨v,hp,hq⟩ := hj
    rw [hk.2]
    exact (hi.ticket (n i) o v).pair hp hq

end Tour

variable [Serre.Available.{0}] {x : Yearly E S} {v : ∀ i, (x i).View}
  {b : U.Branch V}
  {g : ∀ i, (x i).Tour (v i) (x.replay b.base) (fun j => v (b.base j))}

private theorem Tour.Ticket.resume {i : I} {a : (S i).Record} {a'}
    {F : Foot (((x i).year (v i)).rod a) (b.over i)
      (((x.years v).pull b.base).rod a')}
    (t : (g i).Ticket F)
    {X Y : K} {f : (x i).Msg X Y} {f' : ∀ j, (x (b.base j)).Msg X Y}
    (h : ∀ d : (∀ i, (x i).Msg X Y), (g i).Follows (d i) (fun j => d (b.base j)))
    (e : ∀ d : (∀ i, (x i).Msg X Y), d i = f → ∀ᶠ j in (b.over i).f, d (b.base j) = f' j) :
    (g i).Follows f f' := by
  classical
  let d : ∀ i, (x i).Msg X Y := Function.update (fun _ => 0) i f
  have hd : d i = f := Function.update_self ..
  have hf := h d
  rw [hd] at hf
  apply (t.tracks_iff ..).mpr
  refine ((t.tracks_iff ..).mp hf).congr ?_
  filter_upwards [e d hd] with j hj
  rw [hj]

theorem shift_trivial
    (a : ∀ᶠ i in U.f, (g i).Printed (b.over i))
    (r : ∀ᶠ i in U.f, ∀ u (p : ∀ i, (S i).entry u),
      (g i).reel.rel u (p i) (fun j => p (b.base j)))
    (h : ∀ᶠ i in U.f, ∀ X Y (f : ∀ i, (x i).Msg X Y),
      (g i).Follows (f i) (fun j => f (b.base j))) :
    (shift b g).Trivial where
  links m := by
    refine ⟨.of_forall (fun _ => rfl), ?_⟩
    exact r.mono fun i ri u _ => ri u (fun j => (m j).plan u)
  sail m c d f := by
    filter_upwards [a,h] with i ai hi
    intro e
    have t := ai.ticket (m i) (m.pull b.base) e
    refine (t.sail_iff ..).mpr (t.resume (hi _ _) ?_)
    intro k hk
    filter_upwards [b.back i] with j hj
    subst i
    rw [hk, b.slice_base, b.slice_base]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Costume
