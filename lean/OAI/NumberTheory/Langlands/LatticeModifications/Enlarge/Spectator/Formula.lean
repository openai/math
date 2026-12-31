module

public import OAI.NumberTheory.Langlands.ActionA.ModData.Zipped

/-!
# Spectator formula

Compatibility we need of an observation at the *new* coefficient level
with the spectator source. Compare `pairing` lines 313–330 in Paper 4.

* `Represents`: a specified reading for each spectator agrees with the
  action of the actor on a specified naked reading, via a comparison β.
* `via`: reading by change of coefficients, to specify these readings.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Spectator

open scoped Ac
open ActionA

section Formula

variable {S D E : Ac.{0}} [Tensor S]
  {x : ActionA D S} {y : ActionA E S} {F : AF S E} {W : D} {w : AF S D}
  {Γ : AF D E} {X Y : S}

/-- The readings at the chosen spectator sources `w b` are readings of
the action. Compare two ways from realization of the wire `X ⊗ b` to
observation of the seed `W` acted on by `b`. -/
def Represents (β : AI w (x.left W)) (m : x.ModData y Γ)
    (z : (regular S).ModData y F)
    (e : IsoA (F X) (Γ W))
    (r : ∀ b : S, IsoA (F (X ⊗ₒ b)) (Γ (w b))) : Prop :=
  ∀ b, (r b).hom ≫ₐ Γ.map (β.app b).hom =
    (z.zip X b).inv ≫ₐ y.map e.hom (aid b) ≫ₐ (m.move W b).hom

variable {β : AI w (x.left W)} {m : x.ModData y Γ}
  {z : (regular S).ModData y F}
  {e : IsoA (F X) (Γ W)}
  {r : ∀ b : S, IsoA (F (X ⊗ₒ b)) (Γ (w b))}

/-- Change active frames on this side, including by newly available arrows. -/
lemma Represents.change (h : Represents β m z e r) (f : Mor (F Y) (F X))
    {e' : IsoA (F Y) (Γ W)} (he : e'.hom = f ≫ₐ e.hom)
    {r' : ∀ b : S, IsoA (F (Y ⊗ₒ b)) (Γ (w b))}
    (hr : ∀ b, (r' b).hom = z.active.wr f b ≫ₐ (r b).hom) :
    Represents β m z e' r' := by
  intro b
  rw [hr, Mor.seq_assoc, h b, he]
  apply (z.zip Y b).hom_isIso.cancel_left.mp
  rw [raₐ% z.zip_right, IsoA.hom_inv_seq, IsoA.hom_inv_seq,
    ← raₐ% y.map_seq, Mor.seq_aid]

end Formula

variable {D D' E E' S : Ac.{0}} {Γ : AF D E} {Γ' : AF D' E'} {j : AF D D'} {ℓ : AF E E'}

/-- The reading to use at `Γ'` on an object `j W`. -/
def via (R : AI (Γ.seq ℓ) (j.seq Γ')) {W : D} {B : E} (e : IsoA B (Γ W)) :
    IsoA (ℓ B) (Γ' (j W)) :=
  (ℓ.iso e).trans (R.app W)

lemma via_change (R : AI (Γ.seq ℓ) (j.seq Γ')) {W : D} {B C : E}
    {e : IsoA B (Γ W)} {e' : IsoA C (Γ W)}
    {f : Mor C B} (h : e'.hom = f ≫ₐ e.hom) :
    (via R e').hom = ℓ.map f ≫ₐ (via R e).hom := by
  change ℓ.map _ ≫ₐ _ = _
  rw [h, ℓ.map_seq, Mor.seq_assoc]
  rfl

/-- Sometimes the new actor data use an AF which is a variant of the
composite realization: same on objects, provably equal on arrows. -/
structure Variant (F : AF S E) (ℓ : AF E E') where
  map : ∀ {X Y}, Mor X Y → Mor (ℓ (F X)) (ℓ (F Y))
  eqn : ∀ {X Y} (f : Mor X Y), map f = ℓ.map (F.map f)

variable {F : AF S E}

@[implicit_reducible]
def Variant.af (v : Variant F ℓ) : AF S E' where
  obj X := ℓ (F X)
  map := v.map
  map_aid X := by rw [v.eqn, F.map_aid, ℓ.map_aid]
  map_seq f g := by rw [v.eqn, F.map_seq, ℓ.map_seq, v.eqn, v.eqn]
  map_add f g := by rw [v.eqn, F.map_add, ℓ.map_add, v.eqn, v.eqn]

lemma Variant.af_map (v : Variant F ℓ) {X Y} (f : Mor X Y) :
    v.af.map f = ℓ.map (F.map f) :=
  v.eqn _

lemma Variant.af_eq (v : Variant F ℓ) : v.af = F.seq ℓ := by
  rcases v with ⟨m, h⟩
  replace h : @m = fun _ _ => (F.seq ℓ).map := funext fun _ => funext fun _ => funext h
  subst m
  rfl

variable [Tensor S]
  {R : AI (Γ.seq ℓ) (j.seq Γ')}
  {x : ActionA D' S} {y : ActionA E' S} {v : Variant F ℓ}
  {W : D} {w : AF S D} {β : AI (w.seq j) (x.left (j W))}
  {m : x.ModData y Γ'} {z : (regular S).ModData y v.af}
  {X Y : S} {e : IsoA (F X) (Γ W)}
  {r : ∀ b : S, IsoA (F (X ⊗ₒ b)) (Γ (w b))}

/-- Change active frames on the old side and read through the same β. -/
lemma Represents.gauge
    (h : Represents β m z (via R e) (fun b => via R (r b)))
    (A : Active F) (f : Mor (F Y) (F X))
    (compat : ∀ b, ℓ.map (A.wr f b) = z.active.wr (ℓ.map f) b)
    {e' : IsoA (F Y) (Γ W)} (he : e'.hom = f ≫ₐ e.hom)
    {r' : ∀ b : S, IsoA (F (Y ⊗ₒ b)) (Γ (w b))}
    (hr : ∀ b, (r' b).hom = A.wr f b ≫ₐ (r b).hom) :
    Represents β m z (via R e') (fun b => via R (r' b)) :=
  h.change (ℓ.map f) (via_change R he) fun b =>
    (via_change R (hr b)).trans (by rw [compat])

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Spectator
