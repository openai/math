module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Pitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Plan.ShadeMask
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Pitch.PitchCourt

/-!
# Generating a preview from pitches
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Tag Cuisine
variable {I : Type} {M : Machine I} [Serre.Available.{0}]
    {s : PIT.Station I} {v : Viewer M} {Z : Type} [GeneralizedBooleanAlgebra Z]

def Plan.Capacity (p : Plan s v Z) (J : UFrame ℕ) :=
  ∀ {a x u u'},
  p.lease a x u → p.lease (!a) x u' → ∀ z δ, p.allow a x u u' z δ → ∀ ε, 0 < ε →
  ∀ᶠ i in J.f, ∀ {A m E c}, Slot s A m x E c →
    (len _).sb (p.spot i z a x u (.word A E) ⊔ p.spot i z (!a) x u' (.word A E)) ≤
      c * δ + ε*c

/-- Choir of appointments over an auxiliary index and masks. -/
structure Choir (p : Plan s v Z) where
  live : Z → Prop
  casts {i : ℕ} {z : Z} (D : Pitch p i z) : D.Stamp → Prop

namespace Choir

variable {p : Plan s v Z} (Q : Choir p) (J : UFrame ℕ)

def Every (i : ℕ) (z : Z) (P : ∀ D : Pitch p i z, D.Stamp → Prop) :=
  ∀ D ok, Q.casts D ok → P D ok

structure Solo {i : ℕ} {z : Z} (D : Pitch p i z) (ok : D.Stamp) : Prop extends D.Works ok where
  repacks {n : ℕ} {Y : Fin n → I → Tokens} {G : Battery M} {f : ∀ j, StepOp (Y j) G}
      {A m x E c} : Packed s f A m x E c → Packed D.arena.wharf.st f A m x E c

structure Ticket {i : ℕ} {z : Z} (D : Pitch p i z) (b : Bool) (w : Qty) (r : ℚ)
    (t : Baton M) : Prop where
  supports : (Seat.arm D.x D.y b).F.supports w
  pay {n : ℕ} {Y : Fin n → I → Tokens} {G : Battery M} {f : ∀ j, StepOp (Y j) G} :
    (p.side b).d < n → t.Paid (p.side b).s w f → D.Pass b w r f

structure Chorus : Prop where
  exists_live : ∃ z, Q.live z
  casting {z} : Q.live z → ∀ᶠ i in J.f, ∃ (D : Pitch p i z) (ok : D.Stamp), Q.casts D ok
  solo {z} : Q.live z → ∀ᶠ i in J.f, Q.Every i z Solo
  admits {z a x u} : Q.live z → p.lease a x u → ∀ ε, 0 < ε →
    ∀ᶠ i in J.f, Q.Every i z (fun D ok => D.Admits ok a x u ε)
  dead {z a x u} : ¬Q.live z → p.lease a x u → ∀ᶠ i in J.f, p.Dead i z a x u
  crosses {z a x u u'} : Q.live z → p.lease a x u → p.lease (!a) x u' → p.cross a x u u' z →
    ∀ᶠ i in J.f, Q.Every i z (fun D _ => D.Crosses a x u u')
  tickets {b w r} : (p.side b).turn w r →
    ∃ t, (p.side b).Offers J w r t ∧
      ∀ z, Q.live z → ∀ᶠ i in J.f, Q.Every i z (fun D _ => Ticket D b w r (t i))

variable {Q J} (g : Q.Chorus J)
include g

private lemma bridge (z : Z) :
    ∃ y, Q.live y ∧ ∀ a x u, p.lease a x u → ∀ᶠ i in J.f, z = y ∨ p.Dead i z a x u := by
  by_cases l : Q.live z
  · exact ⟨z,l,fun _ _ _ _ => .of_forall fun _ => .inl rfl⟩
  obtain ⟨y,k⟩ := g.exists_live
  exact ⟨y,k,fun _ _ _ h => (g.dead l h).mono fun _ => Or.inr⟩

variable [LengthComplete (bowl s.U v.lamp).C]

lemma Chorus.courts {b w r} {t : ℕ → Baton M}
    (k : ∀ z, Q.live z → ∀ᶠ i in J.f, Q.Every i z (fun D _ => Ticket D b w r (t i))) :
    p.Courts J b w r t := by
  intro n nd z a x u rule lease step ε hε
  obtain ⟨y,l,m⟩ := bridge g z
  filter_upwards [g.casting l,g.solo l,k y l,
    eventually_all.mpr fun v => g.admits l (lease v) _ (div_pos hε (cuff_pos n)),
    eventually_all.mpr fun v => m _ _ _ (lease v)] with i cast sol pay adm via
  obtain ⟨D,ok,wit⟩ := cast
  specialize sol D ok wit
  specialize pay D ok wit
  exact fun paid => fun pack => Plan.via_mask via pack
    (Pitch.fee sol.toWorks (fun v => adm v D ok wit) pay.supports rule step (pay.pay nd paid)
      pack (sol.repacks pack))

lemma Chorus.preview (cap : p.Capacity J) : Preview p J where
  capacity := cap
  issues {b w r} turn := by
    obtain ⟨t,offers,k⟩ := g.tickets turn
    exact ⟨t,offers,g.courts k⟩
  predicts {a x u} lease z ε hε := by
    obtain ⟨y,l,m⟩ := bridge g z
    filter_upwards [g.casting l,g.solo l,g.admits l lease _ (half_pos hε),m _ _ _ lease]
      with i cast sol adm via
    obtain ⟨D,ok,wit⟩ := cast
    exact fun slot => Plan.via_predicts via slot (Pitch.predicts (sol D ok wit).toWorks
      (adm D ok wit) slot)
  carrier {a x u u'} h h' z cross ε hε := by
    by_cases l : Q.live z
    · filter_upwards [g.casting l,g.solo l,g.admits l h _ (half_pos hε),
        g.admits l h' _ (half_pos hε),g.crosses l h h' cross] with i cast sol adm adm' cr
      obtain ⟨D,ok,wit⟩ := cast
      exact fun slot => Pitch.carrier (sol D ok wit).toWorks (adm D ok wit)
        (adm' D ok wit) (cr D ok wit) slot
    · obtain ⟨y,k⟩ := g.exists_live
      filter_upwards [g.casting k,g.admits k h ε hε,g.dead l h] with i cast adm dead
      obtain ⟨D,ok,wit⟩ := cast
      exact fun slot => dead.carries slot u' (mul_nonneg hε.le ((adm D ok wit).worn slot).1)
