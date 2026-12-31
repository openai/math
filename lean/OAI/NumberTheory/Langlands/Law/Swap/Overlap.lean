module

public import OAI.NumberTheory.Langlands.Law.Swap.Proto
public import OAI.NumberTheory.Langlands.MDSProjection
public import OAI.NumberTheory.Langlands.Law.Swap.Shuttle
import OAI.NumberTheory.Langlands.Ctx.Emb.PositionPair
import Mathlib.Tactic.FieldSimp
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Placement with a shared slot -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Swap

open scoped Ac
open Port Ctx

variable {A : Ac.{0}} [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
local notation "ν" => Length.sb (len A)

section
variable {X W D : A} {d r θ : ℝ} {p : Port D X} {U : Sb X}

theorem sb_density (p : Port X W) (w : 0 < len A W) (U : Sb X) :
    ν (p.sub U) = (ν U / len A X) * len A W := by
  obtain ⟨d,e⟩ := p.len_multiple
  have n : len A X ≠ 0 := fun z => w.ne' (by rw [e,z,mul_zero])
  rw [p.sb_place e,e]
  field_simp

private theorem Flat.thin (h : Flat p U r)
    (scale : len A W = d * len A X) (wp : 0 < len A W)
    (mu : ν U = θ * len A X)
    (K : A) (e : IsoA (X ⊗ₒ K) W) (V : Sb (D ⊗ₒ K)) :
    let u := (inl X K).trans (ofIso e)
    let q := (p.tensor (refl K)).trans (ofIso e)
    ν (q.sub V ⊓ u.sub U) ≤ θ * ν (q.sub V) + d*r := by
  intro u q
  have vol : len A K * len A X = len A W := by
    rw [mul_comm, ← len_tObj, (len A).iso e]
  have k := pos_of_mul_pos_left (vol.symm ▸ wp) ((len A).nonneg X)
  have n : len A X ≠ 0 := fun z => wp.ne' (by rw [scale,z,mul_zero])
  have eq : len A K = d := mul_right_cancel₀ n (vol.trans scale)
  have pre : len A (X ⊗ₒ K) = d * len A X := ((len A).iso e).trans scale
  rw [sb_density q wp,inf_comm]
  unfold u q
  rw [sub_trans,sub_trans, ← Port.sub_inf, sub_ofIso,(len A).sb_push_monic e.hom_monic]
  refine (h K k V).trans_eq ?_
  rw [sb_place _ pre,mu,scale,eq]
  ring

end

/-- The overlap is confined to some specified positions. -/
def Shares {β : Type*} {D X T : Ctx β} {I : Type}
    (p : Emb D X) (f : I → Emb X T) : Prop :=
  ∀ i j, i ≠ j → ∀ a b, f i a = f j b → ∃ c, p c = a

theorem Flat.sparse {β : Type*} (L : β → A)
    {D X T : Ctx β} (p : Emb D X)
    {n : ℕ} {f : Fin n → Emb X T} {θ r d : ℝ} {U : Sb (X.eval L)}
    (h : Flat (p.port L) U r)
    (scale : len A (T.eval L) = d * len A (X.eval L)) (wp : 0 < len A (T.eval L))
    (mu : ν U = θ * len A (X.eval L)) (share : Shares p f) :
    Sparse (fun i => ((f i).port L).sub U) θ (d*r) := by
  intro i
  obtain ⟨R,e,eq⟩ := (f i).split
  let q := (p.pair (.refl R)).trans e.emb
  refine ⟨_, q.port L, fun j ne => ?_, ?_⟩
  · have sub : (f j).Sub q := by
      intro b
      obtain ⟨a,v⟩ := e.equiv.surjective (f j b)
      rcases a with a | a
      · obtain ⟨c,rfl⟩ := share i j (Ne.symm ne) a b ((eq a).symm.trans v)
        exact ⟨Sum.inl c,v⟩
      · exact ⟨Sum.inr a,v⟩
    obtain ⟨g,hg⟩ := sub.through L
    exact ⟨g.sub U, by rw [← sub_trans,hg]⟩
  · dsimp only [q]
    rw [show f i = (Emb.inl X R).trans e.emb from Emb.ext fun a => (eq a).symm,
      Emb.port_trans,Emb.port_pair,Emb.port_refl, Emb.port_trans, Emb.port_inl,e.port_emb]
    exact h.thin scale wp mu _ _

variable {T R : Word} {n : ℕ}

structure Stage (n : ℕ) (T R : Word) where
  f : Fin n → Emb T R
  spacing : Spaced f
  home : Posts R
  apart : ∀ i s, (f i).Disjoint (home s)

namespace Stage

variable (t : Stage n T R) (p : Posts T)

def σ (i s) : Shuttle ((p s).trans (t.f i)) (t.home s) :=
  (Shuttle.make ((t.apart i s).trans_left _)).some

def placed (s : Bool) (i : Fin n) : Emb T R :=
  (t.f i).trans (t.σ p i s).perm.emb

theorem anchor (s i) :
    (p s).trans (t.placed p s i) = t.home s := (t.σ p i s).move

theorem shares (s) : Shares (p s) (t.placed p s) := by
  have old i a (n : ¬∃ c, p s c = a) : t.placed p s i a = t.f i a :=
    (t.σ p i s).rest _
      (fun c e => n ⟨c, (t.f i).injective e.symm⟩) (t.apart i s a)
  intro i j ne a b h
  by_contra n
  rw [old i a n] at h
  by_cases m : ∃ c, p s c = b
  · obtain ⟨c,rfl⟩ := m
    rw [← Emb.trans_apply,anchor] at h
    exact t.apart _ _ a c h
  · rw [old j b m] at h
    exact t.spacing _ _ ne a b h

variable {ι : Type} {H : Bool → A} {op : ∀ s, ι → Mor (H s) (H s)}

include p in
theorem make (K : Kit op) (tp : 0 < len A (K.obj T)) (n : ℕ) :
    ∃ R, 0 < len A (K.obj R) ∧ Nonempty (Stage n T R) := by
  obtain ⟨R,r,f,sp⟩ := Spaced.assemble (fun _ : Option (Fin n) => T) K.label (fun _ => tp)
  exact ⟨R,r,⟨⟨fun i => f i,
    fun i j ne => sp _ _ (by simpa),
    fun s => (p s).trans (f none),
    fun _ _ => (sp _ _ (by simp)).trans_right _⟩⟩⟩

end Stage
end OAI.NumberTheory.Langlands.Law.Swap
