module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Portico
public import OAI.NumberTheory.Langlands.LatticeModifications.PointDawn

/-!
# Banners

Fixed data for a pair of point slots at one venue. We work in
the specialization with constant shape. We use an optional
center, for data through years which may have exceptions. The
center is given in the first slot, and transported to the second
slot whenever the quakes agree.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Anchor

open FieldSetup Tags.String Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {ℓ : Nat.Primes} {l : S.Scope ℓ} {a : S.QuakeShape}

@[ext] structure Banner (l : S.Scope ℓ) (a : S.QuakeShape) where
  x : ℕ
  z : ℕ
  root : l.RootDay a
  w : S.clock.Panel → ℝ
  j : ℝ

namespace Banner

variable (b : Banner l a)

def Reads (p : Portico S) : Prop :=
  (p.left b.w).Reads b.root ∧ (p.right b.w).Reads b.root

abbrev Native := S.clock.Native ℓ (a.order false) b.w

section
variable (v : Venue l (fun _ => a))

abbrev Same := v.tag b.x = v.tag b.z

abbrev Center := Option ((v.quake b.x).String false)

def Near (δ : ℝ) (c : b.Center v) : Prop :=
  ∃ y ∈ c, Synch δ b.root y

variable {b v}

lemma Near.mono {δ τ} {c} (h : b.Near v δ c) (t : τ ≤ δ) : b.Near v τ c :=
  h.imp fun _ he => ⟨he.1,he.2.mono t⟩

variable (b v)

abbrev Days (l : S.Scope ℓ) (a : S.QuakeShape) (z : S.clock.Panel → StringTag ℓ) :=
  (⟨a,z⟩ : l.Quake).String false

def move {t t' : S.clock.Panel → StringTag ℓ} (h : t = t') (c : Option (Days l a t)) :
    Option (Days l a t') := h ▸ c

open Classical in
def centerZ (c : b.Center v) : Option ((v.quake b.z).String false) :=
  if h : b.Same v then move h c else none

lemma centerZ_eq (h : b.Same v) (c) : b.centerZ v c = move h c :=
  dite_eq_left h

variable {b v}

private lemma near_move {t t' : S.clock.Panel → StringTag ℓ} (e : t = t') {δ} {c : Option (Days l a t)}
    (h : ∃ y ∈ c, Synch δ b.root y) :
    ∃ y ∈ move e c, Synch δ b.root y := by cases e; exact h

lemma Near.centerZ (e : b.Same v) {δ c} (h : b.Near v δ c) :
    ∃ y ∈ b.centerZ v c, Synch δ b.root y := by
  rw [centerZ_eq _ _ e]
  exact near_move e h

end

variable {I : Type}


abbrev Centers (v : I → Venue l (fun _ => a)) := ∀ i, b.Center (v i)

structure Plaint (v : I → Venue l (fun _ => a)) where
  port : Portico S
  q : Fare
  c : b.Centers v

variable {v : I → Venue l (fun _ => a)}

def Nears (U : UFrame I) (c : b.Centers v) : Prop :=
  ∃ δ > 0, ∀ᶠ i in U.f, b.Near (v i) δ (c i)

def left (p : Portico S) (c : b.Centers v) : Fleck v b.x :=
  ⟨p.left b.w,c⟩

def right (p : Portico S) (c : b.Centers v) : Fleck v b.z :=
  ⟨p.right b.w,fun i => b.centerZ (v i) (c i)⟩

variable {b} {U : UFrame I} {p : Portico S} {c : b.Centers v}

lemma Reads.left (r : b.Reads p) (h : b.Nears U c) :
    (b.left p c).FirstLight U b.root :=
  ⟨r.1,h⟩

lemma Reads.right (r : b.Reads p) (e : ∀ᶠ i in U.f, b.Same (v i)) (h : b.Nears U c) :
    (b.right p c).FirstLight U b.root := by
  obtain ⟨δ,pδ,hd⟩ := h
  refine ⟨r.2,δ,pδ, ?_⟩
  filter_upwards [e,hd] with i ei hi
  exact hi.centerZ ei

lemma Reads.sub (r : b.Reads p) {q} (g : q ≤ p) : b.Reads q := by
  let := l.action
  obtain ⟨d,U,V⟩ := p; obtain ⟨e,U',V'⟩ := q
  change e = d ∧ U' ≤ U ∧ V' ≤ V at g
  obtain ⟨rfl,g₁,g₂⟩ := g
  unfold Reads Blot.Reads Plaque.Geo.Foot.Reads at r ⊢
  exact ⟨r.1.mono (Set.prod_mono (closure_mono g₁) le_rfl),
    r.2.mono (Set.prod_mono (closure_mono g₂) le_rfl)⟩

namespace Plaint

structure Valid (d : b.Plaint v) (U : UFrame I) : Prop where
  reads : b.Reads d.port
  fits : d.q.Fits b.j
  nears : b.Nears U d.c

structure Good (d : b.Plaint v) (U : UFrame I) (Ω : Plaque S) : Prop extends d.Valid U where
  inside : d.port.Inside Ω

variable {d : b.Plaint v} {Ω : Plaque S}

lemma Valid.sub (h : d.Valid U) (g : p ≤ d.port) : ({d with port := p}).Valid U :=
  ⟨h.reads.sub g,h.fits,h.nears⟩

lemma Good.sub (h : d.Good U Ω) (g : p ≤ d.port) : ({d with port := p}).Good U Ω :=
  ⟨h.toValid.sub g,h.inside.sub g⟩

lemma Good.mono (h : d.Good U Ω) {Ω'} (g : Ω ≤ Ω') : d.Good U Ω' :=
  ⟨h.toValid,h.inside.mono g⟩

end Plaint

end Banner

/-- Area in relative displacement space. -/
abbrev area (Ω : Plaque S) : ℝ := (Offset.Haar S.n F S.b).real Ω

end OAI.NumberTheory.Langlands.LatticeModifications.Anchor
