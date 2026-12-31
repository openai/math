module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Actor

/-!
# Insensitivity to smaller order
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

open CategoryTheory.Langlands


set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U}

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

variable {X : Role U r} {b : Audio f C P v} {e : Plays X.A k}
  {h : ℝ} {n : ℕ} {ray : Distance S I} {s : Tint}
  {T T' : X.Tag b N}

def Stays (h : ℝ) (n : ℕ) (T : X.Tag b N) :=
  On N U n fun i m => Killed (v.width i * h) (T i m).obj

lemma Stays.above {g : ℝ} (hg : h ≤ g) (a : Stays h n T) : Stays g n T :=
  a.mono fun i hi m hm => (hi m hm).mono (mul_le_mul_of_nonneg_left hg (v.width_pos i).le)

lemma CoveredRate.stays (a : CoveredRate h n T) : Stays h n T := by
  obtain ⟨_, _, hd⟩ := a
  exact hd.mono fun i hi m hm => (hi m hm).killed

lemma Nearer.trans {T'' : X.Tag b N} (a : Nearer n T T') (g : Nearer n T' T'') :
    Nearer n T T'' := by
  intro ε hp
  filter_upwards [a _ (half_pos hp), g _ (half_pos hp)] with i hi gi m hm
  refine (gap_triangle _ (T' i m) _).trans ?_
  simpa only [← add_mul, add_halves] using add_le_add (hi m hm) (gi m hm)

lemma Earns.via (hx : Stays h n T) (hy : Stays h n T') (a : Nearer n T T')
    (g : Earns e s h n ray T') : Earns e s h n ray T := by
  intro ε hp
  obtain ⟨δ, hd, hg⟩ := g _ (half_pos hp)
  refine ⟨δ, hd, ?_⟩
  change On .. at hx hy
  filter_upwards [hx, hy, a _ (half_pos hp), hg] with i hx hy ha hg m hm
  exact Grant.close (hx m hm) (hy m hm)
    (by rw [show ε - ε/2 = ε/2 by ring]; exact ha m hm) (hg m hm)

lemma Offered.earns (g : Offered e s h n ray T) : Earns e s h n ray T := by
  intro ε hp
  obtain ⟨δ, hd, hg⟩ := g _ hp
  refine ⟨δ, hd, ?_⟩
  filter_upwards [hg] with i hi m hm f hf
  exact hi m hm m.pair (m.here _) f
    (fun a ha => hf _ (Set.mem_iUnion₂.mpr ⟨_, m.here _, ha⟩))

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
