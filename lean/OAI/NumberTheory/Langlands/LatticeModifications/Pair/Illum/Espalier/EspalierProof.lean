module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Espalier.Trellis
public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
import OAI.NumberTheory.Langlands.Probe.Travel
import OAI.NumberTheory.Langlands.Probe.Angles
import OAI.NumberTheory.Langlands.Probe.MeshTail
import OAI.NumberTheory.Langlands.Price.Sends.Supports
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.Tail

/-! # Positive test grid estimates, proof -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Espalier

open Probe DG _root_.CategoryTheory

local notation "δ" => (1/1000 : ℝ)
local notation "δ'" => (1/200 : ℝ)
local notation "ε" => (1/100 : ℝ)

variable {d n : ℕ}

lemma first (i : Width) : i ∈ box (one d) i := fun _ =>
  ⟨le_rfl, le_add_of_nonneg_right (Int.natCast_nonneg _)⟩

lemma left_grid {i} (s : d ≤ n) (hi : i ∈ box (one d) origin) : grid n i :=
  have h : i () ≤ 0 + d := (hi ()).2
  ⟨(hi ()).1, by omega⟩

lemma right_grid {i} (s : d ≤ n) (hi : i ∈ box (one d) (last d n)) : grid n i :=
  have h : (n : ℤ) - d ≤ i () := (hi ()).1
  have k : i () ≤ (n : ℤ) - d + d := (hi ()).2
  ⟨by omega, by omega⟩

section

variable {w : Unit → ℂ}
    {A C D : TriCat.{0}} {P : Price A} {V : Price C} {Q : Price D}
    {Δ : Width → D ⥤ A} {cost : ℝ → ℝ} {F : C ⥤ D}

variable (g : Geometry d n w)
    (ma : MeshAccuracy (one d) Δ P Q w δ cost)
    (mm : MeshMatch V Q F δ)
    (cuts : Boxed (one d) Δ)

section
include g ma

lemma bounded : BoundedGrid d n Q P Δ (cost n) where
  phase {i} _ :=
    let l : left (one d) w (realInt i) ≤ d := by
      simpa [dim, one] using left_le (one d) g.up (realInt i)
    let r : right (one d) w (realInt i) ≤ d := by
      simpa [dim, one] using right_le (one d) g.up (realInt i)
    ⟨fun _ _ h _ hl => ma.eval_ge i h (by linarith),
     fun _ _ h => P.low_mono (ma.eval_low i h) (by linarith)⟩
  mass hi := ma.eval_mass (g.near _ hi)
  box_mass b hb {X _} he := ma.recover_mass (g.near b (by
    rcases hb with rfl | rfl
    · exact left_grid g.fits (first _)
    · exact right_grid g.fits (first _))) X he

lemma finite_exchanges : Exchanges d n Q P Δ δ' where
  left_lower h := fun _ hl => ma.recover_ge _ h (by
    linarith [g.left _ (first _)])
  left_upper hi h := P.low_mono (ma.eval_low _ h) (by
    linarith [g.left _ hi])
  right_lower hi h := fun _ hl => ma.eval_ge _ h (by
    linarith [g.right _ hi])
  right_upper h := Q.low_mono (ma.recover_low _ h) (by
    linarith [g.right _ (first _)])

end

include mm

lemma reflect_ge {X t} (h : Q.Ge t (F.obj X)) : V.Ge t X :=
  V.ge_iff_r.mpr fun q w => le_antisymm
    ((mm.sends.r_le (by norm_num) mm.exact mm.charge q X).trans_eq (Q.ge_iff_r.mp h q w))
    (V.r_nonneg _ _)

lemma reflect_low {X t} (h : Q.Low t (F.obj X)) : V.Low t X :=
  V.low_iff_r.mpr fun q w => le_antisymm
    ((mm.sends.r_le (by norm_num) mm.exact mm.charge q X).trans_eq (Q.low_iff_r.mp h q w))
    (V.r_nonneg _ _)

include g ma

lemma exchanges : Exchanges d n V P (fun i => F ⋙ Δ i) ε where
  left_lower {X _} h := fun _ l =>
    reflect_ge mm ((finite_exchanges g ma).left_lower (X := F.obj X) h) (by linarith)
  left_upper hi h := P.low_mono
    ((finite_exchanges g ma).left_upper hi (mm.sends.low h)) (by linarith)
  right_lower hi h := fun _ l =>
    (finite_exchanges g ma).right_lower hi (mm.sends.ge h) (by linarith)
  right_upper {X _} h := V.low_mono
    (reflect_low mm ((finite_exchanges g ma).right_upper (X := F.obj X) h)) (by linarith)

lemma projected_mass (pos : 0 < cost n) {i} (hi : grid n i) (X) :
    tailConst δ * P.mass ((Δ i).obj (F.obj X)) ≤ 2000 * cost n * V.mass X := by
  rw [show tailConst δ = 1000 by unfold tailConst; norm_num]
  linarith [(bounded g ma).mass hi (F.obj X),
    mul_le_mul_of_nonneg_left (mm.cost X) pos.le]

include cuts

lemma errors (pos : 0 < cost n) :
    Errors d n V P (fun i => F ⋙ Δ i) ε (2000 * cost n) where
  left_lower {X t _} he h := by
    have le := ma.lower cuts mm (by norm_num) (by norm_num)
      (g.near origin (left_grid g.fits (first _))) he (X := X) (p := t) h
    rw [show 2 * δ⁻¹ = 2000 by norm_num] at le
    exact (V.monotone_mass_lower X (by linarith [g.left _ (first _)])).trans le
  right_upper {X t _} he h := by
    have le := ma.upper cuts mm (by norm_num) (by norm_num)
      (g.near (last d n) (right_grid g.fits (first _))) he (X := X) (p := t) h
    rw [show 2 * δ⁻¹ = 2000 by norm_num] at le
    exact (V.antitone_mass_upper X (by linarith [g.right _ (first _)])).trans le
  left_upper X t {i} hi := by
    have low : P.Low (t + ε - δ) ((F ⋙ Δ i).obj (V.lower t X)) :=
      P.low_mono ((finite_exchanges g ma).left_upper hi
        (mm.sends.low (V.lower_low t X))) (by linarith)
    refine (P.mass_upper_triangle _ (show 0 < δ by norm_num)
      ((V.cut t X).ext.map (mm.exact.comp (cuts.exact i)))).trans ?_
    rw [P.mass_of_isZero (P.upper_zero low), add_zero]
    exact (mul_le_mul_of_nonneg_left (P.mass_upper_le ..) (tailConst_pos (by norm_num)).le).trans
      (projected_mass g ma mm pos (left_grid g.fits hi) (V.upper t X))
  right_lower X t {i} hi := by
    have high : P.High (t - ε + δ) ((F ⋙ Δ i).obj (V.upper t X)) :=
      (finite_exchanges g ma).right_lower hi
        (mm.sends.ge (V.high_ge (V.upper_high t X))) (by linarith)
    refine (P.mass_lower_triangle _ (show 0 < δ by norm_num)
      ((V.cut t X).ext.map (mm.exact.comp (cuts.exact i)))).trans ?_
    rw [P.mass_of_isZero (P.lower_zero high), zero_add]
    exact (mul_le_mul_of_nonneg_left (P.mass_lower_le ..) (tailConst_pos (by norm_num)).le).trans
      (projected_mass g ma mm pos (right_grid g.fits hi) (V.lower t X))

end

lemma compose {C D E : TriCat.{0}} {V : Price C} {W : Price D} {Q : Price E}
    {F : C ⥤ D} {G : D ⥤ E} {d : ℝ}
    (h : V.Display W F) (mm : MeshMatch W Q G d) : MeshMatch V Q (F ⋙ G) d where
  exact := h.exact.comp mm.exact
  charge X := (mm.charge _).trans (h.charge X)
  sends := by simpa using h.sends.trans mm.sends
  cost X := by rw [← h.mass]; exact mm.cost _
  recover X := by rw [← h.mass]; exact mm.recover _

public theorem law [BoxedAPI] [ComparisonAPI] : Law where
  shape {_ _} large {p _} sharp :=
    let ⟨g,h,_⟩ := trellis large p.zoom sharp
    ⟨g,h⟩
  estimates {d _} large {p z} sharp _ {A _ _ P V F} disp {_} pos {Q} ma mm := by
    obtain ⟨g,_,up⟩ := trellis large p.zoom sharp
    have proj : MeshMatch V Q (π p F) δ := by
      rw [π, p.zoom.mesh_eq, Strict.comp_h, ← Functor.assoc]
      exact compose (disp.trans (Zoom.display _ _ _ (fun _ => up))) mm
    exact ⟨pos _, proj, bounded g ma, finite_exchanges g ma,
      exchanges g ma proj, errors g ma proj (BoxedAPI.boxed _ _) (pos _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Espalier
