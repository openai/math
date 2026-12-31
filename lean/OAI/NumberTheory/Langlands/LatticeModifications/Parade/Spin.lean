module

public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Square
import OAI.NumberTheory.Langlands.LatticeModifications.Recut

/-!
# Spins

Palette geometry for rotation. Remember: q' is rotated (last leg
of q made first); the palette of q contains translated colors of
the q' palette.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade

open Supply FieldSetup Scope.Quake

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {q q' : l.Quake} {z : S.Leg}
  {a b : Col → S.clock.Color}
  {j : ℕ} {f g : Face}

/-- Palette setting compatible with rotation fee arrow. -/
structure Spun (p : Nat.Primes) (z : S.Leg) (f : Face) (a : Col → S.clock.Color)
    (g : Face) (b : Col → S.clock.Color) : Prop where
  subset : g ⊆ f
  shift i : i ∈ g → Jog.shift p z (a i) (b i)

theorem Spun.ccw (h : Spun p z f a g b)
    (r : Rotate z q false q' false) (o : q.shape.Ordinary) (o' : q'.shape.Ordinary) :
    Hop (.ccw false false z) q' g (left b) q f (left a) where
  subset := h.subset
  links := ⟨o',o,r⟩
  color i hi := ⟨rfl,rfl,h.shift i hi⟩

theorem Spun.expand {k c} (h : Spun p z f a g b) (kpa : Keeps f a k c) :
    Spun p z k c g b where
  subset := h.subset.trans kpa.subset
  shift i hi := kpa.agree i (h.subset hi) ▸ h.shift i hi

theorem Spun.cw (h : Spun p z f a f b)
    (r : Rotate z q false q' false) (o : q.shape.Ordinary) (o' : q'.shape.Ordinary) :
    Hop (.cw false false z) q f (left a) q' f (left b) where
  subset := h.subset
  links := ⟨o,o',r⟩
  color i hi := ⟨rfl,rfl,h.shift i hi⟩

theorem flip_cw {x : q.Pair} {y : q'.Pair} :
    (Jog.cw false false z).Rel x y ↔ (Jog.ccw false false z).Rel y x :=
  and_congr eq_comm Iff.rfl

theorem swirl (r : Rotate z q false q' false) :
    ∃ e : S.clock.Color ≃ S.clock.Color,
      (∀ x, Legal q false x ↔ Legal q' false (e x)) ∧ ∀ x, Jog.shift p z x (e x) := by
  classical
  let u : Fold S.Leg :=
    ⟨0, q.shape.order false, q.shape.nodup _, q.shape.mem _⟩
  let v : Fold S.Leg :=
    ⟨fun x => if x = z then 1 else 0, q'.shape.order false,
     q'.shape.nodup _, q'.shape.mem _⟩
  obtain ⟨m, qu, q'v⟩ := r.shape.order
  have uv : u.Rotate v := ⟨m,z,qu,q'v, by simp [u,v], fun _ h => by simp [u,v,h]⟩
  refine ⟨⟨_,_,S.clock.shift_fold p.val v, S.clock.fold_shift p.val v⟩, fun x => ?_, fun x => ?_⟩
  · have same (t : l.Quake) (w : Fold S.Leg) (h : w.order = t.shape.order false) :
        Legal t false (S.clock.fold p.val w x) ↔ S.clock.Chamber p.val w x := by
      unfold Legal
      rw [← h]
      exact ⟨fun e => ⟨e.1,e.2⟩, fun e => ⟨e.1,e.2⟩⟩
    have i := (same q u rfl).trans ((ClockData.chamber_rotate uv).trans (same q' v rfl).symm)
    rwa [ClockData.fold_of_turn_zero _ _ u _ rfl] at i
  · change Jog.shift p z x (S.clock.fold p.val v x)
    rintro (⟨j|j, k⟩)
    · by_cases h : j = z <;> simp [ClockData.fold_apply,v,Fold.lag,h]
    · simp [ClockData.fold_apply]

theorem Palette.spin (r : Rotate z q false q' false)
    (p' : Palette q' j g b) :
    ∃ a, Palette q j g a ∧ Spun p z g a g b := by
  obtain ⟨e,h,u⟩ := swirl r
  refine ⟨_,p'.map e.symm ?_, .mk (by rfl) fun i _ => ?_⟩
  · intro x h'
    rwa [h, e.apply_symm_apply]
  · simpa using u (e.symm (b i))

theorem Palette.combine (r : Rotate z q false q' false)
    (pa : Palette q j f a) (pb : Palette q' j g b) (dj : Disjoint f g) :
    ∃ c, Palette q j (f ∪ g) c ∧ Keeps f a (f ∪ g) c ∧ Spun p z (f ∪ g) c g b := by
  obtain ⟨_,pa',s⟩ := pb.spin r
  obtain ⟨c,pc,k,k'⟩ := pa.splice pa' (fun _ hf hg => (Finset.disjoint_left.mp dj hf hg).elim)
  exact ⟨c,pc,k,s.expand k'⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Parade
