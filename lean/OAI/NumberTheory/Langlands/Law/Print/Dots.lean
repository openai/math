module

public import OAI.NumberTheory.Langlands.Law.Print.Certificate

/-!
# Recording in parallel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law.Print

open scoped Ac


open Ink Plate

variable {K : Ac.{0}} [Tensor K] [Abel K] [Measured K]
  {p : Bench K → Prop} {P Q R : Bench K} {X : P.H}
  {ι κ : Type} [Fintype ι] [Fintype κ]

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
variable {j : TFun A K} (hj : j.toAF.Scales 1)

variable {Y : κ → A} {a : ∀ t, Option ι → Mor (j (Y t)) (j (Y t))}
  {r : κ → ℝ} {δ : ℝ} (club : Club p) (many : Plenty K) (hp : p P)
  (hn : ∀ t, 0 ≤ r t) (hu : ∀ t, r t ≤ len A (Y t))
  {x : Letters ι X} (hx : ∀ t, score true (a t) x ⊤ = len P.H X * r t)
  (hd : 0 < δ)

omit [Fintype κ] [Abel A] [Measured A] in
private theorem mapped (b : BExt P Q) (t : κ)
    (h : score true (a t) x ⊤ = len P.H X * r t) :
    score true (a t) (b.act x) ⊤ = len Q.H (b X) * r t := by
  rw [act_top, b.len_eq, h]

include hj club many hp hn hu hx hd

omit [Fintype κ] in
private theorem step (D : Finset (κ × Bool)) :
    ∃ Q, p Q ∧ ∃ b : BExt P Q, ∀ d ∈ D,
      ∃ g, Tracks d.2 (a d.1) (b.act x) p
        (bare (len A (Y d.1)) (r d.1) d.2) δ g := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨P,hp,.id _,by simp⟩
  | @insert d D _ ih =>
    obtain ⟨Q,hq,b,k⟩ := ih
    have hn' : 0 ≤ bare (len A (Y d.1)) (r d.1) d.2 := by
      cases d.2
      · exact sub_nonneg.mpr (hu _)
      · exact hn _
    obtain ⟨R,hr,c,g,hg⟩ := track club many hq (bare_top hj (mapped b d.1 (hx _)) _) hn' hd
    refine ⟨R,hr,b.seq c,fun d' h => ?_⟩
    rcases Finset.mem_insert.mp h with rfl|h
    · exact ⟨_,hg⟩
    · obtain ⟨_,t⟩ := k d' h
      exact ⟨_,t.act c⟩

theorem certs :
    ∃ Q, p Q ∧ ∃ (b : BExt P Q) (z : Letters (Dots ι κ) (b X)), body z = b.act x ∧
      ∀ t, Cert p (a t) t z (r t) δ := by
  obtain ⟨Q,hq,b,h⟩ := step hj club many hp hn hu hx hd Finset.univ
  choose g hg using fun d => h d (Finset.mem_univ _)
  exact ⟨Q,hq,b,Sum.elim (b.act x) g,rfl,fun t => ⟨mapped b t (hx _), fun v => hg (t,v)⟩⟩

end OAI.NumberTheory.Langlands.Law.Print
