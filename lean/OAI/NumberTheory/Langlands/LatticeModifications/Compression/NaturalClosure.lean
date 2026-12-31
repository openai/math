module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.NaturalAPI
import OAI.NumberTheory.Langlands.ThermalMaps
import OAI.NumberTheory.Langlands.EN.Splice.SpliceBasic
import OAI.NumberTheory.Langlands.EN.Solar
import OAI.NumberTheory.Langlands.PosReal.Additive

/-! # Thermal naturality closure -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

variable {G H : Geo finiteKit}

lemma transfer [Split G] [Split H] {C : Clear G} {f : Solar G H}
    (hf : C.Preserved f) (w : ℝ) : ThermalTransfer G C H f w where
  cell _ _ _ := ⟨C.cell_mem .., hf.map_cell ..⟩
  thermal _ _ _ := ⟨C.thermal_mem .., hf.map_thermal ..⟩
  state _ _ _ _ _ := ⟨C.state_mem .., hf.map_state ..⟩
  thermal_eq _ _ _ := by rw [← hf.map_thermal, f.norm]
  state_eq _ _ _ _ _ := by rw [← hf.map_state, f.norm]
  cLen_eq := by
    unfold cLen
    congr 1; funext k
    rw [← hf.map_cell, f.lon_map]
  c2_eq := by
    funext u
    unfold c2
    congr 1; funext k
    rw [← hf.map_state, f.norm]
  speed_eq := by
    funext s
    unfold speed
    congr 1; funext k
    dsimp only
    rw [← hf.map_state, ← f.map_push,
      hf _ _ (C.state_mem ..) _ (C.gate _ _ (C.state_mem ..))]


section

variable (g : PosReal → Geo finiteKit) (p : ∀ r s, Splice (g r) (g s) (g (r + s)))
  (r s : PosReal) {M : Lab finiteKit}

def Panel (x : ∀ t, State (g t) M) : Prop :=
  ∀ a b, (p a b).join (x a) (x b) = x (a + b)

lemma panel_zero : Panel g p (fun _ => (0 : State _ M)) :=
  fun _ _ => Splice.join_zero ..

lemma dist_panel_sq (x y : ∀ t, State (g t) M) (hx : Panel g p x) (hy : Panel g p y) :
    dist (x r) (y r) ^ 2 / r.val = dist (x s) (y s) ^ 2 / s.val := by
  have h := PosReal.linear_of_additive (fun t => dist (x t) (y t) ^ 2) (fun _ => sq_nonneg _)
    (fun a b => by rw [← hx, ← hy, Splice.dist_join])
  rw [h r, h s, mul_div_cancel_left₀ _ r.property.ne', mul_div_cancel_left₀ _ s.property.ne']

lemma lon_panel (x : ∀ t, State (g t) M) (hx : Panel g p x) :
    lon (x r) / r.val = lon (x s) / s.val := by
  have ha : Panel g p (fun t => anchor (g t) M 1) :=
    fun _ _ => Splice.join_anchor ..
  rw [lon_eq, lon_eq]
  unfold pairing
  linear_combination
    (dist_panel_sq g p r s _ _ hx (panel_zero g p) +
     dist_panel_sq g p r s _ _ ha (panel_zero g p) -
     dist_panel_sq g p r s _ _ hx ha) / 2


lemma dist_panel (x y : ∀ t, State (g t) M) (hx : Panel g p x) (hy : Panel g p y) :
    dist (x r) (y r) / √r.val = dist (x s) (y s) / √s.val := by
  rw [← sq_eq_sq₀ (by positivity) (by positivity), div_pow, div_pow,
    Real.sq_sqrt r.property.le, Real.sq_sqrt s.property.le]
  exact dist_panel_sq g p r s x y hx hy

variable [∀ t, Split (g t)]

lemma panel_state {ι : Type} [Fintype ι] (b : Box ι) (u : Option (Smooth ι M)) (T) :
    Panel g p (fun t => b.state (g t) u T) :=
  fun _ _ => Splice.join_state ..

open Calibration in
include p in
lemma constants : SameConstants (g r) (g s) r.val s.val where
  thermal_eq b T _ :=
    dist_panel_sq g p r s (fun t => b.thermal (g t) T) _
      (fun _ _ => Splice.join_thermal ..) (panel_zero g p)
  state_eq b _ u T _ :=
    dist_panel_sq g p r s _ _ (panel_state g p b u T) (panel_zero g p)
  cLen_eq := by
    unfold cLen
    congr 1; funext k
    congr 1
    exact lon_panel g p r s (fun t => (cells k none).thermal (g t) 1)
      (fun _ _ => Splice.join_cell ..)
  c2_eq := by
    funext u
    unfold c2
    congr 1; funext k
    congr 1
    exact dist_panel_sq g p r s _ _
      (panel_state g p (boxes k u) (u.map smooth) 1) (panel_zero g p)

  speed_eq := by
    funext u
    unfold speed
    congr 1; funext k
    dsimp only
    congr 1
    let x t := (boxes k u).state (g t) (some (smooth u)) 1
    let e := (boxes k u).shift (smooth u) 1
    have hx : Panel g p x := panel_state g p _ _ _
    exact dist_panel g p r s x (fun t => push e (x t)) hx
      (fun _ _ => by rw [Splice.join_push, hx])

end

/-- Thermal naturality API, closed. -/
public theorem thermalNaturalAPI : ThermalNaturalAPI where
  transfer := by
    intro G _ C H f w h k hf
    have := h.split
    have := k.split
    exact transfer hf w
  splice := by
    intro G H K p w v r h k l
    have := h.split
    have := k.split
    have := l.split
    exact {
      cell _ _ _ := p.join_cell ..
      thermal _ _ _ := p.join_thermal ..
      state _ _ _ _ _ := p.join_state ..
    }
  constants g h p r s := by
    have : ∀ t, Split (g t) := fun t => (h t).split
    exact constants g (fun a b => (p a b).some) r s

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
