module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Take
public import OAI.NumberTheory.Langlands.UFrame.Diagonal
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Audio.Harpsichord.Sonnet

/-!
# A single panel of recordings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Audio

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
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

open Role

variable [U.CI]

omit [GenericKit] [VelocityKit] [Serre.Available] in
private lemma finalCut [Countable J] (p : J → ℕ → I → ℝ → Prop)
    (h : ∀ j ε, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ i in U.f, p j n i ε) :
    ∃ c : I → ℕ, ∀ j, ∃ δ, Tendsto δ U.f (𝓝 0) ∧ ∀ᶠ i in U.f, p j (c i) i (δ i) := by
  obtain ⟨g, -, hg, lg⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨c, hc⟩ := U.diagonal_countable atTop (fun jm : J × ℕ =>
    fun n i => p jm.1 n i (g jm.2)) (fun jm => h _ _ (hg _))
  refine ⟨c, fun j => ?_⟩
  obtain ⟨d, ld, hd⟩ := U.diagonal (fun m => hc (j, m))
  exact ⟨_, lg.comp ld, hd.mono fun i hi => hi _ le_rfl⟩

lemma record
    (pier : Pier.{u} f l) (slow : f.SlowService.{u} l)
    (b : Audio f C P v) {z} (hz : z ∈ N.cone) (D : Program) (n : ℕ) :
    ∃ p : Panel b N, ∀ (A : Badges) (x : r.Valid U A) (a : Badge) (e : Plays A k),
      Tempo r U N A a → (plain x).Rich b N.stand →
      Recording z e a D n p.pitch (p.word D.H x) := by
  obtain ⟨h⟩ := mkHarp pier b N D n
  let Wants (m : Badges × Badge) :=
    ∃ x : r.Valid U m.1, Plays m.1 k ∧ Tempo r U N m.1 m.2 ∧ (plain x).Rich b N.stand
  choose X E pace rich using fun j : Subtype Wants => j.property
  let M (j) := (mirror (Plays.index (E j)) (rich j) hz).some
  obtain ⟨c, hc⟩ := finalCut (U := U)
    (fun j d => TakeAt (M j) (E j) j.val.2 D n
      (h.pitch d) ((h.panels d).word D.H (X j))) (by
      intro j ε he
      obtain ⟨T, song, agree⟩ := h.song pier slow (X j) (E j) (pace j)
      filter_upwards [song.take (M j) (pace j) he] with d hd
      filter_upwards [hd, agree d] with i hi ei m hm
      convert hi m hm using 1
      funext t g; exact ei _ hm t g)
  let p : Panel b N := ⟨fun i => (h.panels (c i)).leaf i, fun i => h.pitch (c i) i⟩
  have use (j : Subtype Wants) :
      Recording z (E j) j.val.2 D n p.pitch (p.word D.H (X j)) :=
    ⟨M j, hc j⟩
  exact ⟨p, fun A x a e f g => use ⟨(A, a), x, e, f, g⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Audio
