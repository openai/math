module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Directory

/-!
# Reference rapid wave
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

open scoped Classical
open Chorale Role Crystal
variable {v : Viewport U} {d : Day Z (Ax S)} {N : Stand r.v Z}
  {h : Theater N v} {c : Cast Z}

namespace Day

variable {ι : Type} [Fintype ι] {d : Day Z ι}

def tempo (d : Day Z ι) (v : Viewport U) (i : I) : Singer.Tempo where
  w := v.width i * d.w
  x := v.width i * d.x
  y := v.width i * d.y

lemma total_tempo (i) :
    (d.tempo v i).H = v.width i * d.book.H := by
  change _ = v.width i * d.through
  rw [through]
  unfold tempo Singer.Tempo.H
  dsimp only
  ring

lemma tempo_x (i) : (d.tempo v i).x = v.width i * d.right.slide := by
  rw [slide_right]
  rfl

lemma tempo_y (i) : (d.tempo v i).y = v.width i * d.left.slide := by
  rw [slide_left]
  rfl

def startTint (d : Day Z ι) (c : Cast Z) :=
  c.tint fun _ => -d.Q.G

def noteTint (d : Day Z ι) (c : Cast Z) :=
  c.tint fun _ => d.Q.G

end Day

namespace Theater.Directory

variable {o : h.Staff} (W : Directory o d)

def rapid : h.Wave := fun k => {
  crowd := (W.book k).seats
  t := fun _ _ => -d.Q.G
  g := fun _ _ => d.Q.G
}

lemma lit (lead : h.leads = c) : W.rapid.Lit d.book c (c.tint 0) := by
  subst c
  intro k
  refine ⟨0, ⟨(W.book k).house d.ref_pos, ?_⟩,
    fun _ ha => h.leads.play _ k ha⟩
  exact Eventually.of_forall fun _ _ _ =>
    ⟨Repertoire.start _, Repertoire.lead _, neg_add_cancel _⟩

lemma play (lead : h.leads = c) : W.rapid.Playing c d.left.ratio := by
  subst c
  intro k
  exact Eventually.of_forall fun i j hj => ⟨d.Q.g_pos, (W.book k).count i j hj⟩

open Singer

lemma scale_read (c : Cast Z) (i x) :
    Theater.chord o i (W.seat i x) ∘ c.embed = W.scale c i x :=
  funext fun k => W.chord c i x k

lemma swell_eq (c : Cast Z) (i x) :
    swell (W.scale c) d.Q.G i x =
      decay (fun _ : Z => -d.Q.G) *
        ∏ k, (Theater.chord o i (W.seat i x) (c.embed k)).atGap d.Q.G := by
  rw [swell, decay, Finset.prod_mul_distrib]
  congr 1
  · simp
  · rw [← W.scale_read]
    rfl

end Theater.Directory

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
