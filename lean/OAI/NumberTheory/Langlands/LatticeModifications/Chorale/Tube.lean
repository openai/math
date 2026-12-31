module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesMix
public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Voice
public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Nozzle

/-!
# Relay tube: merging rolls and voices
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Chorale

open Filter Set
open scoped Topology

set_option autoImplicit false

open Crystal.Singer
open scoped Classical

universe u
variable {I K : Type u} {J : Type} {U : UFrame I} {V : UFrame J} {W : UFrame K}
  {R : J → Type} [∀ j, Fintype (R j)]

/-!
## Merging rolls across racks and years
-/

section
variable (f : Fuses V U W)

/-- Rackwise eventual transfer. -/
lemma rackwise {p : ∀ j, R j → I → Prop}
    (h : ∀ᶠ j in V.f, ∀ r, ∀ᶠ i in U.f, p j r i) :
    ∀ᶠ k in W.f, ∀ r, p (f.outer k) r (f.inner k) :=
  f.together (p := fun j i => ∀ r, p j r i) (h.mono fun _ => eventually_all.mpr)

/-- Grains. -/
def sand (g : J → I → ℝ) (k : K) := g (f.outer k) (f.inner k)

variable (L : ∀ j, R j → Roll I)

abbrev bookroll : Roll K where
  L k := Σ r, (L (f.outer k) r).L (f.inner k)

def pitches {S : Type} (p : ∀ j r, Pitches (L j r).L S) : Pitches (bookroll f L).L S :=
  fun k l => p (f.outer k) l.1 (f.inner k) l.2

lemma bookroll_count {g : J → I → ℝ} {m : ∀ j, R j → ℝ} {a : ℝ}
    (h : ∀ᶠ j in V.f, ∀ r, (L j r).Count U (g j) (m j r))
    (ha : Tendsto (fun j => ∑ r, m j r) V.f (𝓝 a)) :
    (bookroll f L).Count W (sand f g) a := by
  have it := f.tendsto (x := fun j i => ∑ r, (Fintype.card ((L j r).L i) : ℝ) * g j i)
    (h.mono fun _ h' => tendsto_finsetSum _ (fun _ _ => h' _)) ha
  apply it.congr
  intro k
  have e : Fintype.card ((bookroll f L).L k) =
      ∑ r, Fintype.card ((L (f.outer k) r).L (f.inner k)) := Fintype.card_sigma
  rw [e, Nat.cast_sum, Finset.sum_mul]; rfl

/-- Pull costs back through the (injective) filter layout. -/
lemma exists_cost (inj : Function.Injective fun k => (f.outer k, f.inner k))
    (c : ∀ k, (bookroll f L).L k → ℝ) (hc : ∀ k l, 0 ≤ c k l) :
    ∃ d : ∀ j r i, (L j r).L i → ℝ,
      (∀ j r i l, 0 ≤ d j r i l) ∧
      ∀ k r l, d (f.outer k) r (f.inner k) l = c k ⟨r,l⟩ := by
  let h : ∀ p : J × I, ∃ a : ∀ r, (L p.1 r).L p.2 → ℝ,
      (∀ r l, 0 ≤ a r l) ∧
      ∀ k (e : p = (f.outer k, f.inner k)), HEq a (fun r l => c k ⟨r,l⟩) := by
    intro p
    by_cases h : ∃ k, p = (f.outer k, f.inner k)

    · obtain ⟨k, rfl⟩ := h
      refine ⟨fun r l => c k ⟨r,l⟩, fun _ _ => hc .., ?_⟩
      intro i e
      obtain rfl := inj e
      rfl
    · exact ⟨fun _ _ => 0, fun _ _ => le_rfl, fun k e => (h ⟨k,e⟩).elim⟩
  choose d n hd using h
  exact ⟨fun j r i => d (j,i) r, fun _ _ _ _ => n ..,
    fun k r l => congrFun (congrFun (eq_of_heq (hd _ k rfl)) r) l⟩

lemma bookroll_sum {k} (t : (bookroll f L).L k → ℝ) :
    ∑ l, t l = ∑ r, ∑ l, t ⟨r,l⟩ :=
  Fintype.sum_sigma (α := fun r => (L _ r).L _) _

lemma bookroll_sup {α : Type*} [SemilatticeSup α] [OrderBot α] {k}
    (t : (bookroll f L).L k → α) :
    Finset.univ.sup t = Finset.univ.sup fun r => Finset.univ.sup fun l => t ⟨r,l⟩ :=
  Finset.sup_sigma _ _ t

scoped instance pitch_nonempty : Nonempty Pitch :=
  ⟨⟨fun _ => 0, fun _ _ _ => le_rfl, fun _ => le_rfl, fun _ => zero_le_one⟩⟩

section Choose

variable {A : Type*} {B : A → Type*} {l : Filter A}

lemma pick {P : ∀ a, B a → Prop} [∀ a, Nonempty (B a)]
    (h : ∀ᶠ a in l, ∃ x, P a x) : ∃ x : ∀ a, B a, ∀ᶠ a in l, P a (x a) := by
  refine ⟨fun a => if h : ∃ x, P a x then h.choose else Classical.ofNonempty, ?_⟩
  filter_upwards [h] with a ha
  simpa only [dite_eq_left ha] using ha.choose_spec

lemma pickRack {σ : A → Type*} {X : ∀ a, σ a → Type*} [∀ a r, Nonempty (X a r)]
    {P : ∀ a r, X a r → Prop} (h : ∀ᶠ a in l, ∀ r, ∃ x, P a r x) :
    ∃ x : ∀ a r, X a r, ∀ᶠ a in l, ∀ r, P a r (x a r) :=
  pick (P := fun a (x : ∀ r, X a r) => ∀ r, P a r (x r)) (h.mono fun _ => Classical.axiomOfChoice)

instance {I : Type*} : Inhabited (Roll I) := ⟨{ L _ := Unit }⟩

end Choose

end

/-!
## Relay tube for voices

A tube consumes a family of voices, one for each rack in each year.
Produces one merged voice. Raw cuts merge via nozzles; a front map
does the same for the sound quotients and respects cues.
-/

section
variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)] [Serre.Available.{u}]
  [∀ i, TauDepth (C i)]
  {S : Type}

abbrev Voice.Face (x : Voice U C S) := Sb (x.sound.base x.obj)

structure Tube (f : Fuses V U W)
    (X : ∀ j, R j → Voice U C S) (x : Voice W (fun k => C (f.inner k)) S) where
  rate : K → ℝ
  send : ∀ k r, Sb ((X (f.outer k) r).obj (f.inner k)) → Sb (x.obj k)
  rate_pos : ∀ᶠ k in W.f, 0 < rate k
  money : ∀ᶠ k in W.f, ∀ r,
    x.unit k * x.amount =
      rate k * ((X (f.outer k) r).unit (f.inner k) * (X (f.outer k) r).amount)
  works : ∀ᶠ k in W.f, ∀ r, Nozzle (rate k) (send k r)
  front : (∀ j r, (X j r).Face) → x.Face
  mono {a b : ∀ j r, (X j r).Face} : (∀ᶠ j in V.f, ∀ r, a j r ≤ b j r) → front a ≤ front b
  sup (a b : ∀ j r, (X j r).Face) :
    front (fun j r => a j r ⊔ b j r) = front a ⊔ front b
  raw (a : ∀ j r, (X j r).Raw) :
    front (fun j r => (X j r).sound.sub (a j r)) =
      x.sound.sub (fun k => Finset.univ.sup fun r => send k r (a (f.outer k) r (f.inner k)))
  high (s) : front (fun j r => (X j r).cues.high s) ≤ x.cues.high s
  seek (s a) : x.cues.seek s a ≤ front (fun j r => (X j r).cues.seek s a)
  given (s a) : front (fun j r => (X j r).cues.given s a) ≤ x.cues.given s a
  base : front (fun j r => (X j r).cues.base) = x.cues.base

namespace Tube

variable {f : Fuses V U W}
  {X : ∀ j, R j → Voice U C S} {x : Voice W (fun k => C (f.inner k)) S}
  (t : Tube f X x)

def press (a : ∀ j r, (X j r).Raw) : x.Raw :=
  fun k => Finset.univ.sup fun r => t.send k r (a (f.outer k) r (f.inner k))

variable {ε : ℝ} {s : S → ℝ} {a : ∀ j r, (X j r).Raw} {b : x.Raw}

lemma sub_press :
    x.sound.sub (t.press a) = t.front (fun j r => (X j r).sound.sub (a j r)) :=
  (t.raw a).symm

lemma dock (h : ∀ᶠ j in V.f, ∀ r, (X j r).Dock s (a j r)) :
    x.Dock s (t.press a) := by
  rw [Voice.Dock, sub_press]
  exact (t.mono h).trans (t.high s)

lemma dock_of (e : ∀ᶠ k in W.f, b k = t.press a k)
    (h : ∀ᶠ j in V.f, ∀ r, (X j r).Dock s (a j r)) :
    x.Dock s b := by
  rw [Voice.Dock, x.sound.sub_congr e]
  exact t.dock h

lemma lift_of (e : ∀ᶠ k in W.f, b k = t.press a k)
    (h : ∀ᶠ j in V.f, ∀ r, (X j r).Lift ε s (a j r)) :
    x.Lift ε s b where
  dock := t.dock_of e (h.mono fun _ h' r => (h' r).dock)
  rises c hc := by
    rw [x.sound.sub_congr e, sub_press]
    refine (t.seek ..).trans (le_trans ?_ (sup_le_sup le_rfl (t.given ..)))
    rw [← t.sup]
    exact t.mono (h.mono fun _ h' r => (h' r).rises _ hc)

lemma base_press (h : ∀ᶠ j in V.f, ∀ r, (X j r).sound.sub (a j r) = (X j r).cues.base) :
    x.sound.sub (t.press a) = x.cues.base := by
  rw [sub_press, ← t.base]
  exact le_antisymm (t.mono (h.mono fun _ h' r => (h' r).le))
    (t.mono (h.mono fun _ h' r => (h' r).ge))

variable {g : J → I → ℝ}

lemma money_sand :
    ∀ᶠ k in W.f, ∀ r,
      x.unit k * (x.amount * sand f g k) =
        t.rate k * ((X (f.outer k) r).unit (f.inner k) *
          ((X (f.outer k) r).amount * g (f.outer k) (f.inner k))) := by
  filter_upwards [t.money] with k hk r
  rw [← mul_assoc, hk r]
  simp only [sand, mul_assoc]

variable [∀ i, (len (C i)).DepthBounded] [Fintype S]
  {d : ℕ} {D : Drill S}
  {L : ∀ j, R j → Roll I}

include t

lemma cal {p : ∀ j r, Pitches (L j r).L S}
    (h : ∀ᶠ j in V.f, ∀ r, (X j r).Cal d D (g j) (p j r)) :
    x.Cal d D (sand f g) (pitches f L p) := by
  intro q hq
  obtain ⟨a, ha⟩ := pickRack (h.mono fun _ h' r => h' r q hq)
  obtain ⟨v, hv⟩ := pickRack ha
  refine ⟨t.press a, fun s => t.press (fun j r => v j r s),
    t.lift_of (.of_forall fun _ => rfl) (hv.mono fun _ h' r => (h' r).1),
    fun s => t.dock (hv.mono fun _ h' r => (h' r).2.1 s), ?_⟩
  filter_upwards [rackwise f (hv.mono fun _ h' r => (h' r).2.2),
    t.works, t.rate_pos, t.money_sand (g := g)] with k hk works pos money

  simp only [press]
  rw [Finset.sup_comm, bookroll_sum, Finset.mul_sum]
  refine (head_sup ..).trans <| Finset.sum_le_sum fun r _ => ?_
  rw [← (works r).fsup, money r, mul_assoc]
  exact ((works r).head pos.le ..).trans (mul_le_mul_of_nonneg_left (hk r) pos.le)

end Tube

end

end OAI.NumberTheory.Langlands.LatticeModifications.Chorale
