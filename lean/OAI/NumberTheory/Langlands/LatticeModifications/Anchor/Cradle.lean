module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Banner
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Spin

/-!
# Cradle

A CM reference point (through residual tags).
`Supports` means availability of spinning the nest to an aligned slot
geometry.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Anchor

open FieldSetup Tags.String Filter MGL Tori

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {ℓ : Nat.Primes} {l : S.Scope ℓ} {a : S.QuakeShape}

structure Cradle (l : S.Scope ℓ) (a : S.QuakeShape) where
  active : S.Leg → Bool
  D : Cochar S.n S.Emb
  ready : (⟨a,active,D⟩ : l.Nest).Ready

namespace Cradle

abbrev of (n : l.Nest) (h : n.Ready) : Cradle l n.shape :=
  ⟨n.active,n.D,h⟩

variable (n : Cradle l a)

abbrev nest : l.Nest := ⟨a,n.active,n.D⟩

abbrev auxShape (S : FieldSetup F) := Stave S.aux ℤ
abbrev residual (S : FieldSetup F) (p : Nat.Primes) : S.Timbre p := fun _ => Tag.residual _ _

abbrev cm (B : auxShape S) (z : S.Timbre ℓ) : Banner.Days l a z :=
  (n.nest.pose n.ready z B (QuotientGroup.mk 1)).string false

abbrev ref : l.RootDay a := n.cm 1 _

lemma synch {t} {z w} (h : TagSynch t z w) (B) :
    Synch t (n.cm B z) (n.cm B w) :=
  n.nest.synch n.ready B _ _ false h

structure Supports (b : Banner l a) : Prop where
  root : b.root = n.ref
  spun : n.nest.Spun


variable {I : Type} (b : Banner l a)
  {v : I → Venue l (fun _ => a)}

def center (v : I → Venue l (fun _ => a)) (B : auxShape S) : b.Centers v :=
  fun _ => some (n.cm B _)

def Reaches (U : UFrame I) (B : auxShape S) (H : ℝ) (c : b.Centers v) : Prop :=
  ∀ᶠ i in U.f, ∃ y ∈ c i, Synch H (n.cm B ((v i).tag b.x)) y

lemma reaches_center (U : UFrame I) (B H) :
    n.Reaches b U B H (n.center b v B) :=
  Eventually.of_forall fun _ => ⟨_,Option.mem_some.mpr rfl,Synch.refl _⟩

variable {n b} {U : UFrame I} {B : auxShape S} {H : ℝ} {c : b.Centers v}

lemma Reaches.nears (r : n.Reaches b U B H c) (h : 0 < H)
    (near : b.Nears U (n.center b v B)) : b.Nears U c := by
  obtain ⟨d,dpos,g⟩ := near
  refine ⟨_,lt_min dpos h, ?_⟩
  filter_upwards [g,r] with i x y
  obtain ⟨z,hz,hx⟩ := x
  obtain ⟨w,hw,hy⟩ := y
  have : n.cm B _ = z := Option.some.inj hz
  subst z
  exact ⟨_,hw,(hx.mono (min_le_left ..)).trans (hy.mono (min_le_right ..))⟩


variable (n b)

def Bright (U : UFrame I) (v : I → Venue l (fun _ => a)) : Prop :=
  ∃ z, n.nest.Shines z ∧ ∀ H, ∀ᶠ i in U.f, TagSynch H ((v i).tag b.x) z

end Cradle

end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
