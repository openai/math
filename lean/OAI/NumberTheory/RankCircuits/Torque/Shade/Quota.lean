/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Shade.Pass
public import OAI.NumberTheory.RankCircuits.Torque.Shade.Key

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096


namespace Ink

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {X Y Z W : V.Flag}

@[trop_unfold] def Blur (X Y : V.Flag) := X.nd Y ≺ 1

namespace Blur

@[refl] lemma refl (X : V.Flag) : Blur X X := by trop only [X.nd_self]

@[symm] lemma symm (h : Blur X Y) : Blur Y X := by trop only [h,X.nd_comm Y]

lemma trans (h : Blur X Y) (j : Blur Y Z) : Blur X Z := by trop only [h,j,X.nd_triangle Y Z]

instance : Trans (@Blur G _ C V) Blur Blur := ⟨trans⟩

lemma act (h : Blur X Y) (u : V.Aut) : Blur (u • X) (u • Y) := by
  rw [Blur,nd_act]; exact h

lemma absorb {u : V.Aut} (h : Blur X Y) (j : Blur (u • Y) Y) : Blur (u • X) X :=
  ((h.act u).trans j).trans h.symm

lemma add (h : Blur X Y) (j : Blur Z W) : Blur (X+Z) (Y+W) := by
  have l : (X+Z).nd (Y+W) ≤ X.nd Y + Z.nd W := by
    unfold Flag.nd; rw [Flag.unitPt_add, Flag.unitPt_add]; exact X.unitPt.d_add ..
  trop only [h,j,l]

lemma change_gate (h : Blur Z W) (d : X.nd Y ≼ 1) :
    X.npair Z - Y.npair Z =ₐ[2] X.npair W - Y.npair W := by
  xtrop only [h,d,X.abs_npair_diff Y Z W]


lemma pair (h : Blur X Y) (m : Z.nnorm ≼ 1) :
    X.npair Z =ₐ[2] Y.npair Z := by trop only [h,m,X.abs_npair_sub Y Z]

lemma opened {u : V.Aut} (x : Blur (u • X) X) (y : Blur (u • Y) Y) (b : Blur (u • Z) W)
    (d : X.nd Y ≼ 1) (m : Z.box 2) :
    X.npair Z - Y.npair Z =ₐ[2] X.npair W - Y.npair W := by
  have n : (u • Z).nnorm ≼ 1 := by
    rw [Flag.smul_eq, Iso.nnorm_move]
    rtrop only [m.nnorm (by trop) (by norm_num)]
  rw [← u.npair_move X Z, ← u.npair_move Y Z, ← Flag.smul_eq, ← Flag.smul_eq, ← Flag.smul_eq]
  xtrop only [x.pair n,y.pair n,b.change_gate d]

end Blur
end Ink

namespace Ink
open scoped Square.CastFees

variable [PlaceAPI]
variable {z : Archive} {s : Slot} {m : ℕˢ} {D : Rotor z.Spect m}
  {X Y H : (z.main.X s).Flag}


variable {o : Orders z.Spect} {T : Torch z} {reel : HPrime → Shift z.Spect}

structure Cargo (T : Torch z) (s : Slot) (D : Rotor z.Spect m) (o : Orders z.Spect)
    (reel : HPrime → Shift z.Spect) (X : (z.main.X s).Flag) : Prop
    extends Floats z s X where
  odor : ∃ S, Pool S ∧ ∀ L : Lot z s, L.k ⊆ S → ∀ᶠ p in L.typical,
    ∀ h : Shot z s p, ∀ u, h.Key T D o (reel p) u →
      Blur (u • lens z s p X) (lens z s p X)

namespace Cargo

lemma lamp (q : HParam) (n : NS q) (F : Cab z)
    (x : Floats z s X)
    {S} (pool : Pool S) (spec : ∀ p ∈ S, ∀ h : Shot z s p,
      Blur (lens z s p X) (h.grip T D.k (reel p) • lens z s p (F.lamp s q))) :
    Cargo T s D o reel X := by
  refine ⟨x,S,pool,fun L b => ?_⟩
  filter_upwards [L.support] with p hp h _ k
  exact (spec p (b hp) h).absorb (k.lamp F n)

variable (x : Cargo T s D o reel X)
include x

lemma add (j : Paid z s H)
    (safe : ∀ p, ∀ h : Shot z s p, ∀ u, h.Key T D o (reel p) u →
      u • lens z s p H = lens z s p H) :
    Cargo T s D o reel (X + H) := by
  obtain ⟨S,h,f⟩ := x.odor
  refine ⟨x.toFloats.add j,S,h, fun L b => ?_⟩
  filter_upwards [f L b,L.cash x.toFloats j] with p g d h u k
  apply Blur.absorb d
  rw [act_add,safe p h u k]
  exact (g h u k).add (.refl _)

lemma stripe (r : Ready s) {f : Paint z.Spect} (pf : Printable z.main.G f)
    {c : ℝˢ} (hf : ∀ i, |f i| ≤ c) (hc : c ≼ 1) (ord : D.ordered o f) :
    Cargo T s D o reel (X + (z.helm s).stripe f) :=
  x.add (paid_stripe pf r hf hc) (fun _ _ _ k => k.stripe f pf ord)

lemma ramp (r : Ready s) {c : ℝˢ} (hc : c ≼ 1) :
    Cargo T s D o reel (X + (z.main.rampX s).scale c) := by
  refine x.add ((paid_ramp r).scale hc) ?_
  intro p h u k
  rw [h.lens_eq,CutMap.map_scale,← h.lens_eq,act_scale,k.ramp]

end Cargo

structure Rated (z : Archive) (s : Slot) (D : Rotor z.Spect m) : Prop where
  ready : Ready s
  valid : D.Valid s.t
  size : D.Sized
  wide : pencilWidth * s.a / hsqrt (hsqrt packetLog) ≺ m * D.θ
  light : D.bill ≺ s.a * hsqrt packetLog

namespace Rated
variable (r : Rated z s D)
include r

attribute [local trop_trigger hintCast] hintCast_hnatCast

omit [PlaceAPI] in
lemma large {p} (h : Shot z s p) :
    p.num * depth z s p ≺ m * D.θ := by
  have a : pencilWidth = (z.main.n : ℝˢ) := by rfl
  trop only [h.rounds.2,r.wide,a]

variable [Keeps z]

lemma gate_paid (T : Torch z) : Paid z s (D.gate T s) :=
  voucher_paid (r.valid.voucher_gate z.fixture r.ready.mod r.size T) r.ready r.light

omit [Keeps z] in
lemma sorted_paid (o) : Paid z s (D.sorted z s o) :=
  voucher_paid (r.valid.voucher_sorted z.fixture r.ready.mod o) r.ready r.ready.free

lemma quota (ho : hpFree D.strip o)
    (per : ∀ p, Shot z s p → D.Periodic p (reel p))
    (x : Cargo T s D o reel X)
    (y : Cargo T s D o reel Y)
    (d : X.nd Y ≼ 1) :
    X.npair (D.gate T s) - Y.npair (D.gate T s) =ₐ[2]
      X.npair (D.sorted z s o) - Y.npair (D.sorted z s o) := by
  obtain ⟨S,h,f⟩ := x.odor
  obtain ⟨U,g,j⟩ := y.odor
  let L : Lot z s := ⟨r.ready, S ∩ U,h.inter g⟩
  have fs := f L (fun _ m => (HFinset.mem_inter.mp m).1)
  have ju := j L (fun _ m => (HFinset.mem_inter.mp m).2)
  have hb := (r.valid.voucher_gate z.fixture r.ready.mod r.size T).box
  have sb := (r.valid.voucher_sorted z.fixture r.ready.mod o).box
  have a := L.recover x.toFloats (r.gate_paid T) hb y.toFloats d
  have b := L.recover x.toFloats (r.sorted_paid o) sb y.toFloats d
  obtain ⟨p,⟨⟨⟨hp,keyx⟩,keyy⟩,a⟩,b⟩ :=
    ((((L.support.and fs).and ju).and a).and b).exists
  have h := L.shot hp
  obtain ⟨u,k⟩ := h.key T r.valid r.size (r.large h) (per p h) ho
  have ds := h.sq x.toStill y.toStill d
  have opened := Blur.opened (keyx h u k) (keyy h u k) k.bump
    (by xtrop only [ds,d]) (by rw [h.lens_eq]; exact sb.map _)
  trop only [a,b,opened]
