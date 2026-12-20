/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Lens.Cell
public import OAI.NumberTheory.RankCircuits.Lens.Split

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

namespace RadialView

variable {X Y : C.Obj}

/-- Exact length law, allowing products (finite multiplicity).
Used with s moderate. -/
structure Sized (P : RadialView X) (s : Slot) (k : G.R := 1)
    : Prop extends On P s.a s.b where
  k0 : 0 ≤ k
  klim : k.val ≼ 1
  rank {l r : ℝˢ} (c : s.Cell l r) :
    (P.slice l r).rank = k * G.res (s.muOn l r)

theorem slice_prod (P : RadialView X) (Q : RadialView Y) (l r : ℝˢ) :
    (P.prod Q).slice l r = (P.slice l r).prod (Q.slice l r) := by
  ext <;> simp [slice,prod]

namespace Sized

variable {s : Slot} {P : RadialView X} {Q : RadialView Y} {k j : G.R}

theorem prod (p : P.Sized s k) (q : Q.Sized s j) :
    (P.prod Q).Sized s (k+j) := by
  refine ⟨p.toOn.prod q.toOn, add_nonneg p.k0 q.k0, by rtrop [p.klim,q.klim], ?_⟩
  intro l r c
  rw [slice_prod,add_mul,← p.rank c,← q.rank c]
  unfold Hom.rank
  rw [← Obj.Sub.dim_prod]
  congr 1
  apply Obj.Sub.ext; rw [Obj.El.forall_pair]
  simp [hx_mem,Obj.El.exists_pair]

theorem dim (p : P.Sized s k) : X.dim = k * G.res s.mu := by
  have := p.rank s.full
  rw [p.slice_all,s.muOn_full,Hom.rank,
    show (Hom.id X).range = ⊤ by ext; simp [hx_mem]] at this
  exact this

theorem dim_slice_le (p : P.Sized s k) (U : X.Sub)
    {l r : ℝˢ} (c : s.Cell l r) :
    ((P.slice l r).image U).dim ≤ k * G.res (s.muOn l r) := by
  rw [← p.rank c]
  exact Obj.Sub.dim_mono (Hom.image_le_range ..)

theorem dim_mod {g : Scale} (p : P.Sized s k) (hs : s.Mod g)
    (U : X.Sub) : g.Mod U.dim.val := by
  rtrop [p.dim,p.klim,U.dim_nonneg,U.dim_le]

end Sized
end RadialView
end OAI.NumberTheory.RankCircuits.Square
