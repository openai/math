module

public import OAI.NumberTheory.Langlands.LatticeModifications.Prize

/-!
# Non-vacuity

Lower ordinary bound and positive volume force the tiers to be
populated eventually. Use `Terrain.land_allows` for exactly the
pose condition of the sampler; use the sampler count to see all
such poses then give substantial samples.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open scoped Ac

open Supply Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {I : Type} [GenericKit.{0}]
  [VelocityKit.{0}] {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}

namespace Capsule

variable {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type*} {c : Capsule C sites}

omit [VelocityKit] in
lemma audible {v : ℝ} (pos : 0 < v)
    {ok : ℕ → ∀ i, sites i → Prop} (h : c.Paid U ok v) :
    ∃ n, ∀ᶠ i in U.f, ∃ x, ok n i x := by
  obtain ⟨n,K,_,ha⟩ := h.lower _ (half_pos pos)
  refine ⟨n,?_⟩
  filter_upwards [ha] with i ⟨N,R,good,_,large⟩
  cases N with
  | zero =>
    exfalso
    have target : (0 : ℝ) < rk (Finset.univ.sup R) :=
      lt_of_lt_of_le (mul_pos (by linarith) (c.unit_pos _)) large
    simp at target
  | succ _ =>
    obtain ⟨x,hx,_⟩ := good 0
    exact ⟨x,hx⟩

end Capsule

theorem audible {T : I → Terrain l y} {t : Terrain l y}
    {U : UFrame I} {z} {A : Badges} (valid : (Terrain.land T t z).Valid U A)
    (h : Terrain.Paid o T t U z A) :
    ∃ n, ∀ᶠ i in U.f, ∃ P, (Terrain.land T t z).Allows A n i P :=
  Capsule.audible valid.strict.harvest_pos h

variable {A : Badges}

omit [VelocityKit] [GenericKit] in
private lemma fuse {p : Nat.Primes} {l : S.Scope p} {r : Station I l y} {i : I} {n : ℕ}
    (s : ∀ b : A, ∃ P, r.Allows {b.val} n i P) :
    ∃ P, r.Allows A n i P := by
  choose X h using s
  classical
  let u (b) := if hb : b ∈ A then (X ⟨b,hb⟩).offset b else 1
  have one (z : A.slots) : ∃ x : ((r.v i).quake z).Pair, x.Tier n := by
    obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp z.property
    have hz : z.val ∈ ({b} : Badges).slots :=
      Finset.mem_image.mpr ⟨b,Finset.mem_singleton_self _,eq⟩
    exact ⟨_, (h ⟨b,hb⟩).tier ⟨_,hz⟩⟩
  choose Y g using one
  refine ⟨⟨Y,u⟩,g,?_⟩
  intro b hb
  simpa only [u,dite_eq_left hb] using
    (h ⟨b,hb⟩).inside b (Finset.mem_singleton_self b)

/-- Even payment for each singleton suffices. -/
theorem audible_of_single {T : I → Terrain l y} {t : Terrain l y}
    {U : UFrame I} {z} (valid : (Terrain.land T t z).Valid U A)
    (h : ∀ b ∈ A, Terrain.Paid o T t U z {b}) :
    ∃ n, ∀ᶠ i in U.f, ∃ P, (Terrain.land T t z).Allows A n i P := by
  have aux (b : A) :=
    audible (valid.mono (Finset.singleton_subset_iff.mpr b.property)) (h b b.property)
  choose n g using aux
  refine ⟨Finset.univ.sup n,?_⟩
  filter_upwards [eventually_all.mpr g] with i hi
  exact fuse fun b =>
    let ⟨X,k⟩ := hi b
    ⟨X,k.mono (Finset.le_sup (Finset.mem_univ _))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
