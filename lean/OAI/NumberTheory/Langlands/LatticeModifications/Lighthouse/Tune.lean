module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.Heading

/-! Calibrating the price register. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse

open scoped Ac
open PIT LongBridge Ministry Clerk Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω} {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}

open Peak Rees _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall

variable {R : Roster} {B : Wall.Shape R} {x y : Pod B M}

section
variable {v : Arena B M} {Q : Ministry.Floor v.wheel h e}
  {f : Feather s v.F} {θ : e.O.Prices v.m.Q}
  {i : Sail e x} {k : Sail e y} {a : v.Ramp x} {q : Duo x y v}

lemma open_tag (q : Duo x y v) (a : Bracket x y) (j : ℚ) :
    (Bracket.tag q a j).yaw = (Sway.const v.U j,
      q.left.map.yaw a.left.yaw + q.right.map.yaw a.right.yaw) := by
  apply Prod.ext
  · change Sway.const v.U j + 0 + 0 = _
    rw [add_zero, add_zero]
  · change 0 + q.left.map.yaw a.left.yaw + q.right.map.yaw a.right.yaw = _
    rw [zero_add]

lemma Flies.read (g : Flies Q θ i a) (u : x.P.Yaw) :
    θ.read (v.m.Q.costs.cost (qr (a.map.yaw u))) = e.via i.d (i.fee u) := by
  rw [g.ventures.ramp.good.cost_yaw g.ventures.ramp.mount.healthy, g.ventures.read]
  rfl

lemma Launched.tag_read (g : Launched Q f θ i k q)
    {b : Bracket x y} {d z} (o : Faces i k b d z) (j : ℚ) :
    θ.read (v.m.Q.costs.cost (qr (Bracket.tag q b j).yaw.2)) = e.via d z := by
  rw [open_tag]
  dsimp only
  rcases o with ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩
  · rw [u, map_zero, add_zero, g.left.read]
  · rw [u, map_zero, zero_add, g.right.read]

def register (P : v.Envelope L) : Register L v.turret v.Yaw where
  zone := v.m.zone
  prices t m a := P.plate t m (a.1.seq t) a.2
end

variable {v : Council B M} {T : Clerk.Scope Ω} {Q : Ministry.Floor v.st h e}
  {f : Feather s v.st.F} {θ : e.O.Prices v.m.Q}
  {i : Sail e x} {k : Sail e y} {q : Duo x y (v.arena T.R)}

abbrev chart (v : Council B M) (T : Clerk.Scope Ω) (Q : Ministry.Floor v.st h e)
    (θ : e.O.Prices v.m.Q) :=
  register (Q.envelope (v := v.arena T.R) (frame T) θ)

lemma Launched.schedule (g : Launched Q f θ i k q)
    {a : Bracket x y} {d z} (o : Faces i k a d z) (j : ℚ) :
    Booth.rates q (chart v T Q θ) a j = Clerk.schedule Q T d z j := by
  funext t m b
  have hour : (Bracket.tag q a j).yaw.1.seq t = j := by rw [open_tag]; rfl
  unfold Booth.rates chart register Ministry.Floor.envelope
  dsimp only
  rw [hour, g.tag_read o]
  cases b <;> rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse
