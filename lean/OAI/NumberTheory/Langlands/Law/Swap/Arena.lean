module

public import OAI.NumberTheory.Langlands.Law.Swap.Weave
public import OAI.NumberTheory.Langlands.Law.Swap.Publish
public import OAI.NumberTheory.Langlands.Law.Swap.Shuttle

/-! # Arena for two tuples of operators -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Swap

open scoped Ac
open Ctx Port Branch Script NFlag

/-- A word admitting doubled-slot positions and distinguished home slots. -/
structure Arena (Z : Type) (T : Word) where
  seed : Emb (.leaf Label.seed) T
  home : Posts T
  zone (z : Z) : Emb rack T
  spacing : Spaced zone
  clear (z) : seed.Disjoint (zone z)
  away (z s) : (zone z).Disjoint (home s)

namespace Arena

variable {T : Word}
  {A : Ac.{0}} [Abel A] [Tensor A]
  {ι : Type} {H : Bool → A} {op : ∀ s, ι → Mor (H s) (H s)}
  (K : Kit op)

section
variable {Z : Type} (t : Arena Z T)

theorem make [Measured A] [TensorMeasured A]
    (Z : Type) [Finite Z] (hp : ∀ s, 0 < len A (double H s)) (pos : 0 < len A K.P) :
    ∃ T, 0 < len A (K.obj T) ∧ Nonempty (Arena Z T) := by
  obtain ⟨R,r,u,h⟩ := Spaced.assemble (fun _ : Option Z => rack) K.label
    (fun _ => show 0 < len A (K.obj rack) from K.len_rack.symm ▸ mul_pos (hp _) (hp _))
  let B := Ctx.leaf Label.seed
  refine ⟨B.pair R, lt_of_lt_of_eq (mul_pos pos r) (len_tObj _ _).symm, ?_⟩
  exact ⟨⟨.inl .., rackIn ((u none).trans (.inr ..)), fun z => (u z).trans (.inr ..),
    fun _ _ ne => (h _ _ (by simpa)).trans _,
    fun _ _ _ => Sum.inl_ne_inr,
    fun _ _ => ((h _ _ (by simp)).trans _).trans_right _⟩⟩

abbrev posts (z : Z) : Posts T := rackIn (t.zone z)

def bank : Bank Z (double H) K.P (K.obj T) where
  seed := K.seat t.seed
  port z := K.chairs (t.posts z)
  isolate z := by
    obtain ⟨R,q,d,h⟩ := (t.zone z).exists_rest
    exact ⟨_, K.seat q, fun s => (d.symm.trans_right _).apart K.label,
      (h _ _ (t.clear z).symm).through K.label,
      fun w ne s => (h _ _ ((t.spacing z w (Ne.symm ne)).trans_right _)).through K.label⟩

def σ (z : Z) (s) : Shuttle (t.posts z s) (t.home s) :=
  (Shuttle.make ((t.away z s).trans_left _)).some

end

variable {Y J α : Type} {ε : α}
  (t : Arena (Y × J) T) (x : ∀ s, Labeling ε (double H s))

def layout (c : Y → Bool) :
    Layout J (fun y => (x (c y)).chip) K.P (K.obj T) :=
  fit (C := fun y => slot (c y)) K.label (fun y => x (c y)) t.seed
    (fun z => t.posts z (c z.1))
    (fun z => (t.clear z).trans_right _)
    (fun z w ne => ((t.spacing z w ne).trans_right _).trans_left _)

variable [Measured A] [TensorMeasured A]
  [Fintype Y] [Fintype J] [Fintype α]
  {I Z : Type} [Finite I] [Fintype Z] {n : ℕ}
  (F : NFlag n (Sb (copies (Tape α (Y × J) (Y × I)) K.P)))

def display (c : Y → Bool) := (t.layout K x c).out F

theorem gap_flip (h : Aligned (fun s => (x s).op)) (c d : Y → Bool)
    (e : Y ≃ Bool × Z) :
    gap ((t.display K x F c).group e).gather =
      gap ((t.display K x F d).group e).gather :=
  (t.bank K).gap_match e x F h (c ∘ Prod.fst) (d ∘ Prod.fst)

def Lit (j : J) (c : Y → Bool) (D : ℕ) : Prop :=
  Ready op c (fun y => (K.chairs (t.posts (y,j)) (c y)).trans (rep I _))
    (t.display K x F c) D

variable [QLinear A]

theorem proto (j : J) (e : Y ≃ Bool × Z) {D : ℕ}
    (lit : t.Lit K x F j (fun y => (e y).1) D)
    {δ} (dp : 0 < δ)
    (large : 18 * D * len A (copies Y (copies I (K.obj T))) <
      δ * gap ((t.display K x F (fun y => (e y).1)).group e).gather)
    (ink : ∀ (S : Syntax (K.obj T)), K.Allows S →
      (∀ k, S.reads (((K.seat t.seed).array _).sub (F.ge k))) ∧
      ∀ z s a, S.writes ((K.chairs (t.posts z) s).insert ((x s).op a))) :
    K.Proto δ := by
  let c y := (e y).1
  let G := t.display K x F c
  let u y := (t.σ (y,j) (c y)).drive K
  let v y := bankStep (u y) I
  let b := ((Bus.flat I (K.obj T)).many Z).many (Fin n)
  have h : Ready op c (fun y => (K.chairs t.home (c y)).trans (rep I _))
      (G.along (bipro.iso v)) D := by
    have eq (y) :
        ((K.chairs (t.posts (y,j)) (c y)).trans (rep I _)).trans (ofIso (v y)) =
          (K.chairs t.home (c y)).trans (rep I _) := by
      unfold v u
      rw [trans_assoc, bankStep_port, ← trans_assoc, Kit.chairs, Shuttle.drive_port]
    simp_rw [← eq]
    exact Ready.along lit v
  have main : Bridge op (fun s => (K.chairs t.home s).trans b.port) (scan u e G) δ := by
    simp only [b, Bus.many_port, Bus.flat_port, ← trans_assoc]
    apply h.bridge e _ dp
    rw [gap_group_along]
    exact large
  refine K.proto_wrap b t.home ⟨t.seed⟩ (len_pos_of_gap _ main.gap_pos) ?_ main
  intro S k
  exact sees_scan S u e ((t.bank K).screen x F (c ∘ Prod.fst))
    (fun y => Shuttle.writes _ _ k)
    (fun i => (t.bank K).reads_screen S x F _ (ink S k).2 i ((ink S k).1 i))

end Arena
end OAI.NumberTheory.Langlands.Law.Swap
