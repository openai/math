module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Pivot
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Flattening steps and peer contexts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Keel.Ballast

open Supply PIT Course Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {p : Lamps M} {s : Station I} {J : UFrame ℕ}
variable {D : Year I → Tokens} {x : Qty}

/-- Iterated ultrafilter. -/
lemma event {g : Year I → Prop} (h : ∀ᶠ j in J.f, ∀ᶠ i in s.U.f, g ⟨j,i⟩) :
    ∀ᶠ y in (station J s).U.f, g y := h

lemma tends {Z : Type} {g : Year I → Z} {l : Filter Z}
    (h : ∀ᶠ j in J.f, Tendsto (fun i => g ⟨j,i⟩) s.U.f l) :
    Tendsto g (station J s).U.f l :=
  fun _ e => event (h.mono fun _ r => r.eventually e)

/-- Countability of the outer course lets us diagonalize buffer allowances. -/
lemma buffer (hi : Inflating s.U s.K) {m : Addr → ℕ}
    (h : ∀ᶠ j in J.f, (∀ᶠ i in s.U.f, D ⟨j,i⟩ ⊆ (s.K i).tokens) ∧
      Buffered s.U m (fun i => D ⟨j,i⟩)) :
    Buffered (station J s).U m D := by
  let g (j : ℕ) := (∀ᶠ i in s.U.f, D ⟨j,i⟩ ⊆ (s.K i).tokens) ∧
    Buffered s.U m (fun i => D ⟨j,i⟩)
  obtain ⟨C,⟨f,t,b⟩,_,c⟩ := hi.buffered_cover (σ := Subtype g)
    (fun j => j.property.1) (fun j => j.property.2)
  refine ⟨f,t,event (h.mono fun j hj => ?_)⟩
  filter_upwards [b, c ⟨j,hj⟩] with i a d e he using a e (d he)

private lemma allowed
    (h : ∀ᶠ j in J.f, Allowed s.U s.K s.F (fun i => D ⟨j,i⟩)) :
    Allowed (station J s).U (station J s).K (station J s).F D where
  valid := event (h.mono fun _ a => a.valid)
  fits := event (h.mono fun _ a => a.fits)

lemma usage (hi : Inflating s.U s.K) {r : Year I → Set ℕ}
    (h : ∀ᶠ j in J.f, Usage s.U s.K s.F (fun i => r ⟨j,i⟩) (fun i => D ⟨j,i⟩)) :
    Usage (station J s).U (station J s).K (station J s).F r D where
  toAllowed := allowed (h.mono fun _ a => a.toAllowed)
  regular := event (h.mono fun _ a => a.regular)
  roles := event (h.mono fun _ a => a.roles)
  spare :=
    ⟨buffer hi (h.mono fun _ a => ⟨a.valid,a.spare.batchSpare⟩),
     buffer hi (h.mono fun _ a => ⟨a.valid,a.spare.roleSpare⟩)⟩

lemma approaches {q : Year I → Qty}
    (h : ∀ᶠ j in J.f, Approaches s.U s.F (fun i => q ⟨j,i⟩) x) :
    Approaches (station J s).U (station J s).F q x where
  supports := h.exists.choose_spec.supports
  current := event (h.mono fun _ a => a.current)
  le := event (h.mono fun _ a => a.le)
  tendsto := tends (h.mono fun _ a => a.tendsto)

variable {n : ℕ} {t : ℕ → Stride M n} {w : Qty} {b : ℚ}

/-- Combine stride geometries. -/
lemma valid (hi : Inflating s.U s.K)
    (h : ∀ᶠ j in J.f, (t j).Valid s w b) :
    (Stride.flat t).Valid (station J s) w b where
  setup := {
    nonneg := h.exists.choose_spec.setup.nonneg
    approaches := approaches (h.mono fun _ a => a.setup.approaches)
    disj := event (h.mono fun _ a => a.setup.disj)
    pay k := event (h.mono fun _ a => a.setup.pay k)
    rank := event (h.mono fun _ a => a.setup.rank)
    usage := usage hi (h.mono fun _ a => a.setup.usage)
  }
  quiet k := event (h.mono fun _ a => a.quiet k)

structure Mate (s : Station I) (x : Qty) (D : I → Tokens) (m : I → Marker) : Prop where
  spot : OrdMark s x D m
  clear : s.Open D
  price : HasWidth s.U s.F D x

lemma mate (hi : Inflating s.U s.K) {m : Year I → Marker}
    (h : ∀ᶠ j in J.f, Mate s x (fun i => D ⟨j,i⟩) (fun i => m ⟨j,i⟩)) :
    Mate (station J s) x D m := by
  have c := h.exists.choose_spec.spot
  have u := buffer hi (D := D) (h.mono fun _ a => ⟨a.spot.allowed.valid,a.clear.spare⟩)
  exact {
    price := approaches (h.mono fun _ a => a.price)
    spot := {
      white := c.white
      width := {
        supports := c.width.supports
        current := event (h.mono fun _ a => a.spot.width.current)
        le := event (h.mono fun _ a => a.spot.width.le)
        upper z e p := event (h.mono fun _ a => a.spot.width.upper z e p)
      }
      allowed := allowed (h.mono fun _ a => a.spot.allowed)
      marked := event (h.mono fun _ a => a.spot.marked)
      gate := event (h.mono fun _ a => a.spot.gate)
      trim := u
      plain := event (h.mono fun _ a => a.spot.plain)
    }
    clear := ⟨u, event (h.mono fun _ a => a.clear.regular)⟩
  }

lemma fits {m : Year I → Marker} {S : Year I → Tokens}
    (h : ∀ᶠ j in J.f, Fits s (fun i => D ⟨j,i⟩) (fun i => m ⟨j,i⟩) (fun i => S ⟨j,i⟩)) :
    Fits (station J s) D m S :=
  ⟨event (h.mono fun _ a => a.disj), event (h.mono fun _ a => a.before)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Keel.Ballast
