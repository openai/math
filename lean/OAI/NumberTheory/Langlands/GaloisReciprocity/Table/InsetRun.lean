module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Song

/-!
# Inset embeddings in zoom
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open Filter _root_.Topology

variable {t : Terrain} {R : Type} [CommRing R] {Q : Quest t R} {W : Campus t}

open Zoom

structure Reach (L M : Type)
    [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M] where
  hom : LatticeHom L M
  bot : hom ⊥ = ⊥
  inj : Function.Injective hom

namespace Shard

variable {P M : ℕ → Palette} {z : Zoom} {c : ℝ}
  (e : ∀ i, (P i).Edge (M i))

structure Point (z : Zoom) (c : ℝ) : Prop where
  tend : Tendsto (fun i => z.m i * (e i).factor) late (𝓝 c)
  pos : 0 < c

namespace Point

variable {e} (h : Point e z c)

include h in
lemma iff (x y : ∀ i, (P i).Single) :
    z.see (fun i => e i (x i)) = z.see (fun i => e i (y i)) ↔
      ordinary.see x = ordinary.see y := by
  rw [see_eq,Null]
  simp only [RankPP.Edge.rdist_app,← mul_assoc]
  refine ⟨fun eq => ?_,fun eq => by simpa using h.tend.mul (eq_iff.mp eq)⟩
  have r := lim.tendsto_rdist x y
  simp only [one_mul] at r
  exact rdist_eq_zero.mp ((mul_eq_zero.mp
    (tendsto_nhds_unique (h.tend.mul r) eq)).resolve_left h.pos.ne')

def fn : Shard P → z.View (fun i => (M i).Single) :=
  Quotient.lift (fun x => z.see (fun i => e i (x i))) fun x y eq =>
    (h.iff x y).mpr (Quotient.sound eq)

def reach : Reach (Shard P) (z.View (fun i => (M i).Single)) where
  hom :=
    { toFun := h.fn
      map_sup' := fun x y => Quotient.inductionOn₂ x y fun x y =>
        congrArg z.see (funext fun i => (e i).app_sup (x i) (y i))
      map_inf' := fun x y => Quotient.inductionOn₂ x y fun x y =>
        congrArg z.see (funext fun i => (e i).app_inf (x i) (y i)) }
  bot := congrArg z.see (funext fun i => (e i).app_bot)
  inj := by
    intro x y
    obtain ⟨a,rfl⟩ := ordinary.exists_rep x
    obtain ⟨b,rfl⟩ := ordinary.exists_rep y
    exact (h.iff a b).mp

lemma weighs_reach (x) : Weighs (h.reach.hom x) (c * rk x) := by
  obtain ⟨y,rfl⟩ := ordinary.exists_rep x
  refine (weighs_iff (fun i => e i (y i))).mpr ?_
  simp only [RankPP.Edge.rk_app,← mul_assoc]
  exact h.tend.mul (mass_tendsto y)

lemma full (f : ∀ i, (e i).Full) (x) (le : x ≤ h.reach.hom ⊤) :
    ∃ y, h.reach.hom y = x := by
  obtain ⟨a,rfl,g⟩ := z.rep_le (x:=fun i => (e i) ⊤) le
  choose b q using fun i => f i _ (g i)
  exact ⟨ordinary.see b,congrArg z.see (funext q)⟩

end Point

end Shard

/-- Tour inset into some zoom at a given horizontal cut. -/
structure Install (a : Tour W) (D : Series t) (cut : D.S) where
  s : Reach a.S D.S
  w (p : Rolls t) : Reach (a.play.wheel p) (D.wheel p)
  read (p j x) : (w p).hom (a.read p j x) = D.read p j (s.hom x)
  top : s.hom ⊤ = cut
  full (x) : x ≤ cut → ∃ y, s.hom y = x
  weighs (x) : Weighs (s.hom x) (mass cut * rk x)

namespace Tour

variable (b : Tour W) (z : Zoom)

abbrev stage : Series t := ⟨z,fun i => (b.d i).toDesk⟩

lemma install (g : W.World) (x : (b.stage z).S) (m : Modest x) (n : x ≠ ⊥)
    (flat : ∃ y, (b.stage z).hs y = x) :
    ∃ a : Tour W, Nonempty (Install a (b.stage z) x) := by
  have p : 0 < mass x :=
    by simpa only [mass_bot] using mass_lt m (bot_lt_iff_ne_bot.mpr n)
  obtain ⟨u,k⟩ := flat
  obtain ⟨y,rfl⟩ := z.exists_rep u
  have Y := m.mass (fun i => (b.d i).hs (y i)) k
  simp only [RankPP.Emb.rk_app] at Y
  let v i := if 0 < rk (y i) then y i else ⊤
  have vp (i) : 0 < rk (v i) := by
    unfold v; split
    · assumption
    · rw [Palette.rk_top_one]; exact zero_lt_one
  have agree : ∀ᶠ i in late, v i = y i := by
    filter_upwards [Y.eventually (lt_mem_nhds p),z.mn] with i h t
    exact ite_eq_left (pos_of_mul_pos_right h t)
  choose d r e using fun i => g.inset (b.d i) (v i) (vp i)
  have T := Y.congr' (f₂:=fun i => z.m i * rk (r i).top)
    (agree.mono fun i l => by dsimp; rw [e,l])
  have s : Shard.Point (fun i => (r i).s) z (mass x) := ⟨by
    simp only [Desk.Inset.s_factor]; exact T,p⟩
  have w (j : Rolls t) : Shard.Point (fun i => (r i).w (j i)) z (mass x) := ⟨by
    simp only [Desk.Inset.w_factor]; exact T,p⟩
  have top : s.reach.hom ⊤ = x := by
    refine Eq.trans ?_ k
    exact z.agree (agree.mono fun i l =>
      ((r i).s_top.trans (by rw [e,l];rfl)))
  refine ⟨⟨d⟩,⟨s.reach,fun j => (w j).reach,?_,top,?_,s.weighs_reach⟩⟩
  · intro q j X
    obtain ⟨a,rfl⟩ := ordinary.exists_rep X
    exact congrArg z.see (funext fun i => (r i).w_read (q i) j (a i))
  · intro X l
    exact s.full (fun i => (r i).s_full) X (l.trans_eq top.symm)

end Tour

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
