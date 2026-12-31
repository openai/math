module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.AlignOps
public import OAI.NumberTheory.Langlands.FundamentalCurve.SeeMap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.TestMap
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Shift.IsMarked.MarkCompare

/-! # Alignment transport -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions

variable {k : Type} [Field k] [Points k] {n n' : ℕ} {K K' : Kit k}
variable {D D' : Display k} {P P' : Type}
  [AddCommGroup P] [Module ℝ P] [AddCommGroup P'] [Module ℝ P']
variable {L : Orders D P} {L' : Orders D' P'} {X : D.Test} {X' : D'.Test}
  {b : Bunch K.G.Z n} {b' : Bunch K'.G.Z n'}
  {F : Panel K b X.base.unop} {F' : Panel K' b' X'.base.unop}
  {m : Metering K} {m' : Metering K'}
variable {s : L.S} {s' : L'.S} {g : X.base.unop ⟶ X'.base.unop} {φ : P →ₗ[ℝ] P'}
  {r : Shift K K' b b'} {t : K.T n} {x : K.TRaw b} {p e ρ : P}
  {E : Trop k (L.O s X)} {ε : ℝ}

lemma Writes.map (h : Writes L X F s x p e E)
    (a : F.Maps F' r g) (u : TestMap L X L' X' g φ s s') :
    Writes L' X' F' s' (r.pullTRaw x) (φ p) (φ e) (Trop.map (Reg.pullO g u.patch).hom E) := by
  obtain ⟨d,hd,h⟩ := h
  refine ⟨Trop.map r.f.hom d, hd.map r.pullRaw r.f (fun p => (r.total_pullRaw p).symm), ?_⟩
  have eq : incCut L X F s ≫ Reg.pullO g u.patch = r.f ≫ incCut L' X' F' s' := by
    unfold incCut Orders.inc
    rw [Category.assoc, Reg.inc_pullO, ← Category.assoc, a, Category.assoc]
  rw [← trop_comp, ← eq, trop_comp, ← map_sub]
  exact h.maps (fun ht => u.test ht)

variable [Points.HeightAPI k] [NeZero n]

lemma Close.map (h : Close m t ε x)
    (v : m.Valid) (v' : m'.Valid) (w : r.Metered m m') :
    Close m' (r.pullT t) (K.weight r.z * ε) (r.pullTRaw x) :=
  ((w.marked v v').dist_tensor_le x t).trans
    (mul_le_mul_of_nonneg_left h (K.weight_pos _).le)

variable [NeZero n']

lemma Approx.map (h : Approx L X F m s t p e ε E)
    (v : m.Valid) (v' : m'.Valid) (a : F.Maps F' r g) (w : r.Metered m m')
    (u : TestMap L X L' X' g φ s s') :
    Approx L' X' F' m' s' (r.pullT t) (φ p) (φ e) (K.weight r.z * ε)
      (Trop.map (Reg.pullO g u.patch).hom E) := by
  obtain ⟨x,c,hx⟩ := h.writes
  exact ⟨⟨r.pullTRaw x,c.map v v' w,hx.map a u⟩, h.slim.map v v' a w u.patch⟩

variable [Lattice P] [Lattice P'] [IsOrderedAddMonoid P] [IsOrderedModule ℝ P] [L.Law]

theorem Aligns.map (h : Aligns L X F m s ρ t p)
    (v : m.Valid) (v' : m'.Valid) (a : F.Maps F' r g) (w : r.Metered m m')
    (u : TestMap L X L' X' g φ s s') (hn : 0 ≤ φ ρ) :
    Aligns L' X' F' m' s' (φ ρ) (r.pullT t) (φ p) := by
  refine ⟨hn, u.fit h.fits, fun ε hε => ?_⟩
  have hp := K.weight_pos r.z
  obtain ⟨E',h'⟩ := h.approx₂ ε _ hε (div_pos hε hp)
  have hh := h'.map v v' a w u
  rw [map_smul, mul_div_cancel₀ _ hp.ne'] at hh
  exact ⟨_,hh⟩

theorem Aligned.map (h : Aligned L X F m t p)
    (v : m.Valid) (v' : m'.Valid) (a : F.Maps F' r g) (w : r.Metered m m')
    (u : ∀ s, ∃ s', TestMap L X L' X' g φ s s') (hφ : Monotone φ) :
    Aligned L' X' F' m' (r.pullT t) (φ p) := by
  obtain ⟨s,_,h⟩ := h
  obtain ⟨_,u⟩ := u s
  exact (h.map v v' a w u ((map_zero φ).symm.le.trans (hφ h.nonneg))).aligned

theorem Aligned.transport (h : Aligned L X F m t p)
    (v : m.Valid) (v' : m'.Valid) {G : DisplayMap D' D}
    (c : L.Comparable L' G φ) (f : G.obj X' ⟶ X)
    (a : F.Maps F' r (baseMap f).unop) (w : r.Metered m m') :
    Aligned L' X' F' m' (r.pullT t) (φ p) := by
  refine h.map v v' a w (fun s => ?_) c.mono
  obtain ⟨_,t⟩ := c.transports s
  exact ⟨_, TestMap.transport t f⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
