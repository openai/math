/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Reads
public import OAI.NumberTheory.RankCircuits.Flags.MeanValue
public import OAI.NumberTheory.RankCircuits.Flags.Iso

/-!
# Cut maps on views
-/

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Obj
open NSA Growth HX
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}

open HX.Obj
variable {κ₁ : HX.Sig G} {D : HX G κ₁}

@[expose] def Descends (V : (C.views g).Obj) (W : (D.views g).Obj)
    (f : CutMap V.carrier W.carrier) : Prop :=
  ∀ X Y : V.carrier.Flag, X.Fits g → Y.Fits g → V.Tiny (X.over Y) →
    W.Tiny ((f.map X).over (f.map Y))

variable {V : (C.views g).Obj} {W : (D.views g).Obj}
    {f : CutMap V.carrier W.carrier}

def Descends.map (_ : V.Descends W f) (p : V.Pt) : W.Pt :=
  W.project (f.map p.lift_raw.choose) (p.lift_raw.choose_spec.fits.map f)

variable (h : V.Descends W f)

theorem Projects.map {p : V.Pt} {X} (x : V.Projects X p) :
    W.Projects (f.map X) (h.map p) :=
  let y := p.lift_raw.choose_spec
  ⟨x.fits.map f, le_antisymm
    (W.project_le.mpr (h _ _ x.fits y.fits ((x.le_iff y).mp le_rfl)))
    (W.project_le.mpr (h _ _ y.fits x.fits ((y.le_iff x).mp le_rfl)))⟩

namespace Descends

theorem map_project (X) (hx : Flag.Fits X g) :
    h.map (V.project X hx) = W.project (f.map X) (hx.map f) :=
  ((V.projects_project X hx).map h).eq.symm

@[legal] theorem legal_map : Legal (@map G g κ C κ₁ D) := by
  legal_intro I v hv w hw k hk d hd p hp
  obtain ⟨x,l,b,rfl⟩ := projects hp.asLegal
  simp only [map_project]
  legal

theorem mono : Monotone h.map := by
  intro p q e
  obtain ⟨P,hp⟩ := p.lift_raw
  obtain ⟨Q,hq⟩ := q.lift_raw
  exact ((hp.map h).le_iff (hq.map h)).mpr (h _ _ hp.fits hq.fits ((hp.le_iff hq).mp e))

@[simp] theorem const (a) : h.map (V.const a) = W.const a := by
  have e : g.Tiny (a.val - a.val) := by rtrop
  apply ((Projects.const V e (V.up_val a)).map h).uniq
  rw [f.map_const]; exact Projects.const W e _

@[simp] theorem zero : h.map 0 = 0 := h.const 0

theorem shift (p : V.Pt) (a) : h.map (p.shift a) = (h.map p).shift a := by
  obtain ⟨P,hp⟩ := p.lift_raw
  have e : g.Tiny (a.val - a.val) := by rtrop
  apply ((hp.shift e (V.up_val a)).map h).uniq
  rw [f.map_shift]; exact (hp.map h).shift e _

theorem scale (p : V.Pt) (a : g.R) : h.map (a • p) = a • h.map p := by
  obtain ⟨P,hp⟩ := p.lift_raw
  have e : g.Tiny (a.val - a.val) := by rtrop
  apply ((hp.scale e (V.up_val a)).map h).uniq
  rw [f.map_scale]; exact (hp.map h).scale e _

end Descends

theorem small_sub_leak (V : (C.views g).Obj) (x y : V.carrier.Sub) :
    V.Small (x.leak y) := by
  rtrop [V.small_dim,x.leak_nonneg y,x.leak_le_dim y,x.dim_le]

/-- Preserves the normalized subspace geometry. -/
@[expose] def CutIsometry (V : (C.views g).Obj) (W : (D.views g).Obj)
    (f : CutMap V.carrier W.carrier) : Prop :=
  ∀ x y, W.read ((f x).leak (f y)) = V.read (x.leak y)

namespace CutIsometry

variable (k : V.CutIsometry W f)
include k

theorem over {X Y} (hx : Flag.Fits X g) (hy : Flag.Fits Y g) :
    W.read ((f.map X).over (f.map Y)) = V.read (X.over Y) := by
  suffices ((f.map X).over (f.map Y)) / W.unit =ₐ[G.res g.v] X.over Y / V.unit by
    rtrop [W.small_over (hx.map f) (hy.map f),V.small_over hx hy,V.le]
  obtain ⟨b,_,m,x,y⟩ := hx.both hy
  layer t
  rw [f.cut_map,f.cut_map]
  rcases le_or_gt t (-b) with a|a
  · simp [x.low a,y.low a]
  rcases lt_or_ge b t with c|c
  · simp [x.high c,y.high c]
  right
  rtrop [V.le,k (X.cut t) (Y.cut t),V.small_sub_leak (X.cut t) (Y.cut t),
    W.small_sub_leak (f (X.cut t)) (f (Y.cut t))]

theorem descends : V.Descends W f := by
  intro X Y hx hy
  rw [← V.read_eq_zero (V.small_over hx hy),
    ← W.read_eq_zero (W.small_over (hx.map f) (hy.map f)), k.over hx hy]
  exact id

theorem owe_zero (p q : V.Pt) : (h.map p).owe (h.map q) 0 = p.owe q 0 := by
  obtain ⟨P,hp⟩ := p.lift_raw
  obtain ⟨Q,hq⟩ := q.lift_raw
  rw [← (hp.over hq).2, ← ((hp.map h).over (hq.map h)).2]
  exact k.over hp.fits hq.fits

theorem owe (p q : V.Pt) (a) : (h.map p).owe (h.map q) a = p.owe q a := by
  simpa [h.shift,Pt.owe_shift] using k.owe_zero h (p.shift a) q

theorem embeds : Embeds h.map where
  mono := h.mono
  const := h.const
  d p q := by
    apply le_antisymm <;> apply Pt.d_le_of_owe_le <;> intro t _ <;> rw [k.owe]

end CutIsometry
end OAI.NumberTheory.RankCircuits.Arena.Obj
