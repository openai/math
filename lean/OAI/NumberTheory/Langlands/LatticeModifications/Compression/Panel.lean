module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StageMinimal
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Trials

/-!
# Panels

A rectangular patch for compression, `comp:patch`. This file is about its
exact geometry. We have a box and marked lattice. The outer grid, on the
box sides, contains the marked lattice. The working (inner) grid is tiled
by the boxes. Modulo periods this yields an outer catalyst and inner
noise coordinates. A panel has a message label mapped to

* outer catalyst c
* noise letter k
* latent letter u including any smoothing bit.

The message map reads c with **negative** k (modulo periods). The desired
state to compare with compression is the panel target: outer signal times
box thermal on k and latent.

We describe translation on the mesh modulo periods, and relate a panel to
its stage with a catalyst for the working grid.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression
open EN Canvas Lab

variable {ι B : Type} [AddCommGroup B] {σ : V ι}
  {H : Geo finiteKit} {T : ℝ} {M : Lab finiteKit} {D : ALab finiteKit}
  {m : Msg ι B M} {J : Mark ι B D}

namespace Box
variable (b : Box ι)

abbrev outer (σ : V ι) (B : Type) [AddCommGroup B] := grid (b.side σ) B
abbrev inner (σ : V ι) (B : Type) [AddCommGroup B] := grid (b.mesh σ) B

lemma outer_le (σ : V ι) : b.outer σ B ≤ b.inner σ B := grid_le (b.side_mem_mesh σ)

lemma trans_node (hp : Vpos σ) :
    Transversal (b.outer σ B) (b.inner σ B) (b.node σ) where
  le := b.outer_le _
  mem := b.node_mem σ
  inj he := (b.trans_point hp).inj (Cong.of_mem (mem_grid_iff.mp he.mem))
  cover y hy := by
    obtain ⟨k, hk⟩ := (b.trans_point hp).cover _ (mem_grid_iff.mp hy)
    exact ⟨k, .of_mem (mem_grid_iff.mpr hk.mem)⟩

lemma node_cong (σ : V ι) (k n) :
    Cong (b.outer σ B) (b.node σ (k + n)) (b.node σ k + b.node σ n) :=
  .of_mem (mem_grid_iff.mpr (b.point_add ..).mem)

structure Address (σ : V ι) (o : Catalyst ι B) (y : G ι B) (c : o.C) (k : b.Noise) : Prop where
  mem : y + b.node σ k ∈ b.outer σ B
  eq : o.q (y + b.node σ k) = c

/-- Correction to outer point under a move by d, changing k to k'. -/
def adjust (σ : V ι) (d : G ι B) (k k' : b.Noise) :=
  d + b.node σ k' - b.node σ k

lemma adjust_mem {d n} (hd : Cong (b.outer σ B) (b.node σ n) d) (k) :
    b.adjust σ d k (k - n) ∈ b.outer σ B :=
  ((hd.symm.add (.refl _)).trans (by simpa using (b.node_cong (B:=B) σ n (k - n)).symm)).mem

variable {b} {o : Catalyst ι B}
namespace Address
variable {y : G ι B} {c} {k : b.Noise}

lemma inner (a : b.Address σ o y c k) : y ∈ b.inner σ B := by
  simpa using sub_mem (b.outer_le σ a.mem) (b.node_mem σ k)

lemma move (a : b.Address σ o y c k) (ho : o.Valid (b.outer σ B))
    {d n} (hd : Cong (b.outer σ B) (b.node σ n) d) :
    b.Address σ o (y + d) (c + o.q (b.adjust σ d k (k - n))) (k - n) := by
  have hj := b.adjust_mem hd k
  have e : y + d + b.node σ (k - n) = (y + b.node σ k) + b.adjust σ d k (k - n) := by
    unfold adjust; abel
  constructor
  · exact e.symm ▸ add_mem a.mem hj
  · rw [e, ho.add _ a.mem _ hj, a.eq]

end Address

variable (b) [Fintype ι]

/-- A triangular gate on address coordinates, controlled by latent. -/
def move (σ : V ι) (o : Catalyst ι B) {U : Lab finiteKit}
    (d : U → G ι B) (n : U → b.Noise) :
    Gate (o.C.lab.prod (b.noise.lab.prod U)) (o.C.lab.prod (b.noise.lab.prod U)) where
  toEquiv := {
    toFun := fun (c, k, u) => (c + o.q (b.adjust σ (d u) k (k - n u)), k - n u, u)
    invFun := fun (c, k, u) => (c - o.q (b.adjust σ (d u) (k + n u) k), k + n u, u)
    left_inv := by rintro ⟨_, _, _⟩;simp
    right_inv := by rintro ⟨_, _, _⟩;simp
  }
  isMap' := trivial

end Box

variable [Fintype ι]

structure Panel (ι B : Type) [Fintype ι] (M : Lab finiteKit) where
  b : Box ι
  o : Catalyst ι B
  U : Lab finiteKit
  smooth : Option (Smooth ι U)
  e : Gate M (o.C.lab.prod (b.noise.lab.prod U))

namespace Panel
variable (p : Panel ι B M)

abbrev c (v : M) := (p.e v).1
abbrev k (v : M) := (p.e v).2.1
abbrev u (v : M) := (p.e v).2.2

structure Valid (m : Msg ι B M) (J : Mark ι B D) : Prop where
  msg : m.Valid
  mark : J.Valid
  le : J.J ≤ p.b.outer m.σ B
  model : p.o.Models J.J0 (p.b.outer m.σ B)
  addr v : p.b.Address m.σ p.o (m.m v) (p.c v) (p.k v)
  smooth : m.smooth = pullSmooth p.u p.smooth
  supports : p.b.Supports p.smooth

abbrev Blessed (m : Msg ι B M) (J : Mark ι B D) (a : Catalyst ι B) : Prop :=
  a.Models J.J0 (p.b.inner m.σ B)

/-- Panel target. -/
def target (J : Mark ι B D) (T : ℝ) (x : State H D.lab) : State H M :=
  push p.e.symm (p.o.signal J T x ⊗ₑ p.b.state H p.smooth T)

abbrev stage (a : Catalyst ι B) := Stage.mk a p.b

variable {x : State H D.lab} {I : Type*}

lemma tile_target (v : I → M) :
    tile v (p.target J T x) =
      tile (fun i => p.c (v i)) (p.o.signal J T x) *
        tile (fun i => (p.k (v i), p.u (v i))) (p.b.state H p.smooth T) := by
  rw [target, tile_push, tile_tens]
  rfl

def move (σ : V ι) (d : p.U → G ι B) (n : p.U → p.b.Noise) : Panel ι B M :=
  {p with e := p.e.trans (p.b.move σ p.o d n)}

namespace Valid
variable {p} (h : p.Valid m J)
include h

lemma covers : p.o.Covers (p.b.outer m.σ B) J := h.model.covers le_rfl h.le

lemma low [Control H] [Split H] (cap : Caps D x 0 T) :
    LowAll (p.target J T x) 0 :=
  ((h.covers.caps_signal h.mark cap).lowAll.tens (p.b.low_state H _ _ cap.le)).push _

lemma le_inner : J.J ≤ p.b.inner m.σ B := h.le.trans (p.b.outer_le _)

lemma exists_fine [Finite B] : ∃ a, p.Blessed m J a :=
  h.mark.exists_models (p.b.mesh_pos h.msg.pos) h.le_inner

lemma base {a} (ha : p.Blessed m J a) : (p.stage a).Base m J :=
  ⟨⟨ha.covers le_rfl h.le_inner, h.smooth.symm ▸ p.b.supports_pull h.supports p.u,
    fun v => (h.addr v).inner⟩, ha⟩

end Valid



namespace Valid
variable {p} (h : p.Valid m J) {a : Catalyst ι B} (ha : p.Blessed m J a)
include h ha

/-- Put address into the fine catalyst. -/
def pack : Gate (p.o.C.lab.prod p.b.noise.lab) a.C.lab :=
  ha.encode (h.model.transversal.prod ((p.b.trans_node h.msg.pos).neg))

lemma pack_addr {y : G ι B} {c k}
    (hy : p.b.Address m.σ p.o y c k) :
    h.pack ha (c, k) = a.q y := by
  let ht := h.model.transversal.prod ((p.b.trans_node h.msg.pos).neg)
  rw [pack, ha.encode_apply]
  refine (ha.eq (ht.mem _) hy.inner).mpr ?_
  rw [←hy.eq]
  simpa using (h.model.rep_q hy.mem).add (.refl (-p.b.node m.σ k))

def packM : Gate M (a.C.lab.prod p.U) :=
  (p.e.trans (Gate.assoc ..).symm).trans ((h.pack ha).prod (.refl _))

lemma packM_apply (v : M) : h.packM ha v = (a.q (m.m v), p.u v) :=
  Prod.ext (h.pack_addr ha (h.addr v)) rfl

lemma tile_signal [Control H] (cap : Caps D x 0 T)
    (y : I → G ι B) (c k) (hy : ∀ i, p.b.Address m.σ p.o (y i) (c i) (k i)) :
    tile (fun i => a.q (y i)) (a.signal J T x) =
      tile c (p.o.signal J T x) * tile k (anchor H p.b.noise.lab T) := by
  have hm := fun i => (hy i).mem
  have eq : y = fun i => (y i + p.b.node m.σ (k i))+ -p.b.node m.σ (k i) := by simp
  change tile (a.q ∘ y) (a.signal J T x) = _
  rw [←ha.glow h.le_inner h.mark cap (fun i => (hy i).inner), eq]
  erw [glow_refine h.le (h.covers.display h.mark) ((h.base ha).covers.display h.mark)
    cap (p.b.trans_node h.msg.pos).neg k hm, h.model.glow h.le h.mark cap hm]
  rw [mul_comm]
  congr 2
  funext i
  exact (hy i).eq

end Valid
end Panel
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
