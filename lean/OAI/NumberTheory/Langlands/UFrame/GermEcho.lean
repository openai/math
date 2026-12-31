module

public import OAI.NumberTheory.Langlands.UFrame.GermSpool
public import OAI.NumberTheory.Langlands.Transverse.Echo
import OAI.NumberTheory.Langlands.UFrame.Diagonal

/-!
# Staircase diagonalization in a germ category

A `U.germ S` object is a bounded sequence. Given a sequence of these, we can
diagonalize along `j : I → ℕ`. To avoid choosing the diagonal upfront (before
knowing what we must preserve), we work eventually for a particular filter
`flow` on `I → ℕ`. If a predicate of `(n,i)` eventually holds (first choose `n`
large, then `i` modulo `U`), it eventually holds on the diagonal (for `flow`-most
`j`, for `U`-most `i` at the pair `(j i,i)`). Moreover countably many such
requirements can be combined: `flow` is countably closed. When `U` is countably
incomplete, satisfying countably many such requirements is possible; this
proves properness of `flow`.

For example if a sequence of objects has mass one, typically (`flow`) its diagonal
is bounded and again has mass one. Sequences of arrows can likewise be diagonalized;
arrow equations then typically hold, as equality in the germ category only requires
eventual agreement.

This supplies precisely `Echo` on the germ category.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open Filter Transverse
open scoped Ac Topology

variable {I : Type} (U : UFrame I) {N : I → Ac.{0}} [∀ i, Tensor (N i)]
  (S : ∀ i, SpoolData (N i))

abbrev flow : Filter (I → ℕ) :=
  countableGenerate {s | ∃ P : ℕ → I → Prop,
    (∀ᶠ n in atTop, ∀ᶠ i in U.f, P n i) ∧
    ∀ j, (∀ᶠ i in U.f, P (j i) i) → j ∈ s}

lemma diagonalize (P : ℕ → I → Prop) (h : ∀ᶠ n in atTop, ∀ᶠ i in U.f, P n i) :
    ∀ᶠ j in U.flow, ∀ᶠ i in U.f, P (j i) i :=
  CountableGenerateSets.basic ⟨P, h, fun _ hj => hj⟩

lemma flow_neBot [U.CI] : U.flow.NeBot := by
  constructor
  intro h
  have h : ∅ ∈ U.flow := h ▸ mem_bot
  obtain ⟨T, hT, hTc, hTe⟩ := mem_countableGenerate_iff.mp h
  choose P hp hp' using (fun s : T => hT s.2)
  have : Countable T := hTc
  obtain ⟨j, hj⟩ := U.diagonal_countable atTop P hp
  exact hTe (a := j) (fun s hs => hp' ⟨s, hs⟩ _ (hj _))

lemma diagLimit (d : ℕ → I → ℝ) (h : ∀ n, Tendsto (d n) U.f (𝓝 1)) :
    ∀ᶠ j in U.flow, Tendsto (fun i => d (j i) i) U.f (𝓝 1) := by
  obtain ⟨s, hs⟩ := (𝓝 (1 : ℝ)).exists_antitone_basis
  simp_rw [hs.toHasBasis.tendsto_right_iff] at h ⊢
  simp only [forall_const] at h ⊢
  exact eventually_countable_forall.mpr fun k =>
    U.diagonalize (fun n i => d n i ∈ s k) (.of_forall fun n => h n k)

namespace GermEcho

variable {U S}

def coord (X : U.germ S) (i : I) : N i := X.1.atU i

def cl (X Y : U.germ S) (f : ∀ i, Mor (coord X i) (coord Y i)) : Mor X Y :=
  U.arrow X.1 Y.1 f

def Frame (X : ℕ → U.germ S) (X' : (I → ℕ) → U.germ S) :=
  PLift (∀ᶠ j in U.flow, ∀ i, coord (X (j i)) i = coord (X' j) i)

def diag (X : U.germ S) : Frame (fun _ => X) (fun _ => X) :=
  ⟨.of_forall fun _ _ => rfl⟩

lemma select {J : Type} {l : Filter J} {A : J → Type} [∀ j, Nonempty (A j)] {P : ∀ j, A j → Prop}
    (h : ∀ᶠ j in l, ∃ a, P j a) :
    ∃ a : ∀ j, A j, ∀ᶠ j in l, P j (a j) :=
  ⟨fun j => Classical.epsilon (P j), h.mono fun _ hj => Classical.epsilon_spec hj⟩

lemma battery (X : ℕ → U.germ S) (h : ∀ n, (U.germMass S).mass (X n) = 1) :
    ∃ X', ∃ _ : Frame X X', ∀ᶠ j in U.flow, (U.germMass S).mass (X' j) = 1 := by
  have hh := U.diagLimit (fun n i => (S i).mass (coord (X n) i)) (fun n => by
    rw [← h n]
    exact U.tendsto_spoolMass S (U.ungerm S (X n)))
  have H : ∀ᶠ j in U.flow, ∃ Z : U.germ S,
      (∀ i, coord (X (j i)) i = coord Z i) ∧ (U.germMass S).mass Z = 1 := by
    refine hh.mono fun j hj => ?_
    have hb := hj.eventually (ge_mem_nhds (show (1 : ℝ) < 2 by simp))
    let Z := U.prodObj N (fun i => coord (X (j i)) i)
    exact ⟨⟨Z, 2, hb⟩, fun _ => rfl, hj.limUnder_eq⟩
  obtain ⟨X', hx⟩ := select H
  exact ⟨X', ⟨hx.mono fun _ h => h.1⟩, hx.mono fun _ h => h.2⟩

variable {X Y Z W : ℕ → U.germ S} {X' Y' Z' W' : (I → ℕ) → U.germ S}

def mul (x : Frame X X') (y : Frame Y Y') :
    Frame (fun n => X n ⊗ₒ Y n) (fun j => X' j ⊗ₒ Y' j) :=
  ⟨(x.down.and y.down).mono fun _ h i => congrArg₂ (· ⊗ₒ ·) (h.1 i) (h.2 i)⟩

/-- Equality including equality of endpoints, for representative level arrows. -/
inductive Same {C : Ac.{0}} : ∀ {A B : C}, Mor A B → ∀ {A' B' : C}, Mor A' B' → Prop
  | refl {A B : C} (f : Mor A B) : Same f f

namespace Same

variable {C : Ac.{0}} {A B D E A' B' D' E' : C}
  {f : Mor A B} {f' : Mor A' B'}

lemma cross (ha : A = A') (hb : B = B') (f : Mor A B) : ∃ f' : Mor A' B', Same f f' := by
  subst A' B'; exact ⟨_, .refl f⟩

lemma equal {g : Mor A B} {g' : Mor A' B'} (hf : Same f f') (hg : Same g g') :
    f = g → f' = g' := by
  cases hf; cases hg; exact id

lemma seq {g : Mor B D} {g' : Mor B' D'} (hf : Same f f') (hg : Same g g') :
    Same (f ≫ₐ g) (f' ≫ₐ g') := by
  cases hf; cases hg; exact .refl _

lemma aid (ha : A = A') : Same (aid A) (aid A') := by
  subst A'; exact .refl _

lemma zero (ha : A = A') (hb : B = B') : Same (0 : Mor A B) (0 : Mor A' B') := by
  subst A' B'; exact .refl _

variable [Tensor C]

lemma tensor {g : Mor D E} {g' : Mor D' E'} (hf : Same f f') (hg : Same g g') :
    Same (f ⊗ₐ g) (f' ⊗ₐ g') := by
  cases hf; cases hg; exact .refl _

lemma assoc (ha : A = A') (hb : B = B') (hc : D = D') :
    Same (tAssoc A B D).hom (tAssoc A' B' D').hom := by
  subst A' B' D'; exact .refl _

end Same

/-- Diagonalization: choose fixed source representatives; eventually (`j`)
the target arrows have representatives matching these on the entire diagonal. -/
def Link (_ : Frame X X') (_ : Frame Y Y') (f : ∀ n, Mor (X n) (Y n))
    (f' : ∀ j, Mor (X' j) (Y' j)) : Prop :=
  ∃ a : ∀ n i, Mor (coord (X n) i) (coord (Y n) i),
    (∀ n, cl (X n) (Y n) (a n) = f n) ∧
    ∀ᶠ j in U.flow, ∃ b, cl (X' j) (Y' j) b = f' j ∧
      ∀ i, Same (a (j i) i) (b i)

lemma repr (A B : U.germ S) (f : Mor A B) : ∃ a, cl A B a = f :=
  U.arrow_surjective A.1 B.1 f

lemma arrow (x : Frame X X') (y : Frame Y Y') (f : ∀ n, Mor (X n) (Y n)) :
    ∃ f', Link x y f f' := by
  choose a ha using fun n => repr _ _ (f n)
  have : ∀ᶠ j in U.flow,
      ∃ b : ∀ i, Mor (coord (X' j) i) (coord (Y' j) i), ∀ i, Same (a (j i) i) (b i) := by
    filter_upwards [x.down, y.down] with j hx hy
    exact Classical.skolem.mp fun i => Same.cross (hx i) (hy i) (a (j i) i)
  obtain ⟨b, hb⟩ := select this
  exact ⟨fun j => cl _ _ (b j), a, ha, hb.mono fun j h => ⟨b j, rfl, h⟩⟩

variable {x : Frame X X'} {y : Frame Y Y'} {z : Frame Z Z'} {w : Frame W W'}

lemma cl_eq {A B : U.germ S} {a b} : cl A B a = cl A B b ↔ ∀ᶠ i in U.f, a i = b i :=
  U.arrow_eq

lemma equal {f f' g g'} (hf : Link x y f f') (hg : Link x y g g')
    (h : ∀ᶠ n in atTop, f n = g n) : ∀ᶠ j in U.flow, f' j = g' j := by
  obtain ⟨a, ha, da⟩ := hf
  obtain ⟨b, hb, db⟩ := hg
  have e := U.diagonalize (fun n i => a n i = b n i) (h.mono fun n h =>
    cl_eq.mp ((ha n).trans (h.trans (hb n).symm)))
  filter_upwards [da, db, e] with j ha hb e
  obtain ⟨a', ha, ea⟩ := ha
  obtain ⟨b', hb, eb⟩ := hb
  rw [← ha, ← hb, cl_eq]
  exact e.mono fun i => (ea i).equal (eb i)

lemma seq {f f' g g'} (hf : Link x y f f') (hg : Link y z g g') :
    Link x z (fun n => f n ≫ₐ g n) (fun j => f' j ≫ₐ g' j) := by
  obtain ⟨a, ha, da⟩ := hf
  obtain ⟨b, hb, db⟩ := hg
  refine ⟨fun n i => a n i ≫ₐ b n i, fun n => ?_, ?_⟩
  · exact congrArg₂ (· ≫ₐ ·) (ha n) (hb n)
  filter_upwards [da, db] with j ha hb
  obtain ⟨a', ha, ea⟩ := ha
  obtain ⟨b', hb, eb⟩ := hb
  rw [← ha, ← hb]
  exact ⟨fun i => a' i ≫ₐ b' i, rfl, fun i => (ea i).seq (eb i)⟩

lemma tensor {f f' g g'} (hf : Link x y f f') (hg : Link z w g g') :
    Link (mul x z) (mul y w) (fun n => f n ⊗ₐ g n) (fun j => f' j ⊗ₐ g' j) := by
  obtain ⟨a, ha, da⟩ := hf
  obtain ⟨b, hb, db⟩ := hg
  refine ⟨fun n i => a n i ⊗ₐ b n i, fun n => ?_, ?_⟩
  · exact congrArg₂ (· ⊗ₐ ·) (ha n) (hb n)
  filter_upwards [da, db] with j ha hb
  obtain ⟨a', ha, ea⟩ := ha
  obtain ⟨b', hb, eb⟩ := hb
  rw [← ha, ← hb]
  exact ⟨fun i => a' i ⊗ₐ b' i, rfl, fun i => (ea i).tensor (eb i)⟩

end GermEcho

open GermEcho

public theorem nonempty_germEcho [U.CI] : Nonempty (Echo (U.germMass S).mass) := by
  exact ⟨{
    I := I → ℕ
    u := U.flow
    proper := U.flow_neBot
    countable := inferInstance
    Frame := Frame
    diag := diag
    mul := mul
    Link := Link
    battery := battery
    arrow := GermEcho.arrow
    equal := equal
    ident := fun x =>
      ⟨fun _ _ => aid _, fun _ => rfl, x.down.mono fun _ h =>
        ⟨fun _ => aid _, rfl, fun i => .aid (h i)⟩⟩
    zero := fun x y =>
      ⟨fun _ _ => 0, fun _ => rfl, (x.down.and y.down).mono fun _ h =>
        ⟨fun _ => 0, rfl, fun i => .zero (h.1 i) (h.2 i)⟩⟩
    seq := GermEcho.seq
    tensor := tensor
    assoc := fun {X X' Y Y' Z Z'} x y z => by
      refine ⟨fun n i => (tAssoc (coord (X n) i) (coord (Y n) i) (coord (Z n) i)).hom,
        fun _ => rfl, ?_⟩
      filter_upwards [x.down, y.down, z.down] with j hx hy hz
      exact ⟨fun i => (tAssoc (coord (X' j) i) (coord (Y' j) i) (coord (Z' j) i)).hom,
        rfl, fun i => .assoc (hx i) (hy i) (hz i)⟩
    pair := fun f => by
      obtain ⟨a, ha⟩ := GermEcho.repr _ _ f
      exact ⟨fun _ => a, fun _ => ha, .of_forall fun _ => ⟨a, ha, fun _ => .refl _⟩⟩
  }⟩

end OAI.NumberTheory.Langlands.UFrame
