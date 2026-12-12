module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.CellSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.CellBlock
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaBasic
import OAI.NumberTheory.Transcendence.Groups.Lie.Generate
import Mathlib.Analysis.Matrix.Order

/-!
# An adapted Cayley frame

Take normalized graph columns for one half of the basis and their conjugates for
the other half. The complex structure acts diagonally, and the skew Hermitian
form from the polarization has diagonal matrix. In this frame our group thus
has the Lie grading, and it is star-stable.

This also gives a converse to domain transitivity: the Lie slice domain is the
intersection of the flag orbit with Siegel space. Indeed, for such a flag and
its conjugate, we can transport the two simultaneously by adjusting transport
of one using a vector group. This uses the computation of the orbit in the
adapted chart.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Cell

attribute [local instance 100] LieRing.ofAssociativeRing
open Groups Exponential.Siegel Matrix Flags Set

variable {g : ℕ}

open Complex (I)
open Filter Topology
open scoped Matrix.Norms.Elementwise

local notation "Ω" => Matrix.J (Fin g) ℂ

def flipGL : GLFlag g :=
  ⟨fromBlocks 0 1 1 0, fromBlocks 0 1 1 0,
    by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩

structure Frame (τ : Mat g) (F : GLFlag g) : Prop where
  moves : Moves F 0 τ
  pol : F.valᴴ * Ω * F.val = -I • signGL.val
  complex : cx (C τ) * F.val = I • (F.val * signGL.val)
  conjugate : twist cc F = F * flipGL

variable {τ z : Mat g}

theorem lag (x y : Mat g) :
    (Flags.graph x)ᵀ * Ω * Flags.graph y = y - xᵀ := by
  simp [Matrix.mul_assoc, Flags.graph, Matrix.J, transpose_fromRows, fromBlocks_mul_fromRows,
    fromCols_mul_fromRows, sub_eq_add_neg]

theorem C_graph (h : IsSiegel τ) :
    cx (C τ) * Flags.graph τ = -I • Flags.graph τ := by
  have hw : W τ * Flags.graph τ = 0 := by simp [W, Flags.graph, fromCols_mul_fromRows]
  ext i j
  have hv : W τ *ᵥ (Flags.graph τ).col j = 0 :=
    funext fun k => congrArg (fun A => A k j) hw
  exact congrFun (h.W_mulVec_eq_zero.mp hv) i

open scoped MatrixOrder in
private theorem normalize {m : Matrix (Fin g) (Fin g) ℝ} (h : m.PosDef) :
    ∃ r, rᵀ * m * r = 1 := by
  obtain ⟨v, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg
  have hv := (IsUnit.mul_iff.mp h.isUnit).2
  refine ⟨(hv.unit⁻¹).val, ?_⟩
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc,
    Matrix.mul_assoc, show v * (hv.unit⁻¹).val = 1 from hv.unit.val_inv, Matrix.mul_one, ← transpose_mul,
    show v * (hv.unit⁻¹).val = 1 from hv.unit.val_inv, transpose_one]

theorem cx_cc {n : Type} (v : Matrix n n ℝ) : (cx v).map cc = cx v := by
  ext; apply Complex.conj_ofReal

theorem cc_cc {m n : Type} (v : Matrix m n ℂ) : (v.map cc).map cc = v := by
  ext; apply starRingEnd_self_apply

theorem im_sub (τ : Mat g) : τ - τ.map cc = I • cx ((2:ℝ) • Y τ) := by
  ext i j
  simp [cc, cx, Y]
  apply Complex.ext <;> simp
  ring

theorem frame (h : IsSiegel τ) : ∃ F, Frame τ F := by
  obtain ⟨r, hr⟩ := normalize (h.2.smul (by norm_num : 0 < (2:ℝ)))
  let p := Flags.graph τ * cx r
  let w := τ.map cc
  let q := Flags.graph w * cx r
  have cp : p.map cc = q := by
    rw [Matrix.map_mul, show (Flags.graph τ).map cc = Flags.graph w from
      map_graph cc.toRingHom _, cx_cc]
  have cq : q.map cc = p := cp ▸ cc_cc p
  let s := fromCols p q
  have hs : sᴴ = fromRows qᵀ pᵀ := by
    change (s.map cc)ᵀ = _
    rw [fromCols_map, cp, cq, transpose_fromCols]
  have gram (x y : Mat g) (hx : x.IsSymm) :
      (Flags.graph x * cx r)ᵀ * Ω * (Flags.graph y * cx r) =
      (cx r)ᵀ * (y-x) * cx r := by
    rw [← Matrix.mul_assoc, transpose_mul, Matrix.mul_assoc (cx r)ᵀ, Matrix.mul_assoc (cx r)ᵀ,
      lag, hx.eq]
  have hw : w.IsSymm := h.1.map _
  have hn : (cx r)ᵀ * (τ-w) * cx r = I • 1 := by
    rw [im_sub, Matrix.mul_smul, Matrix.smul_mul, ← cx_transpose, ← cx_mul, ← cx_mul, hr, cx_one]
  have hpol : sᴴ * Ω * s = -I • signGL.val := by
    rw [hs, fromRows_mul, fromRows_mul_fromCols, gram _ _ hw, gram _ _ hw, gram _ _ h.1,
      gram _ _ h.1, ← neg_sub τ w, Matrix.mul_neg, Matrix.neg_mul, hn]
    simp [signGL, fromBlocks_smul, fromBlocks_neg]
  have hu' : IsUnit (sᴴ * Ω * s) := by
    rw [hpol, Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr Complex.I_ne_zero)).map _).mul (Units.isUnit _)
  have hu := (IsUnit.mul_iff.mp hu').2
  refine ⟨hu.unit, ?_, hpol, ?_, ?_⟩
  · apply act_of_image_eq (w := cx r)
    simp [Flags.image, Flags.graph, s, fromCols_mul_fromRows, p]
  · have hp : cx (C τ) * p = -I • p := by
      rw [← Matrix.mul_assoc, C_graph h, Matrix.smul_mul]
    have hq := congrArg (Matrix.map · cc) hp
    have hsm : (-I • p).map cc = I • p.map cc := by ext; simp
    rw [Matrix.map_mul, hsm, cx_cc, cp] at hq
    simp [signGL, s, mul_fromCols, fromCols_mul_fromBlocks, hp, hq, smul_fromCols]
  · apply Units.ext
    change (fromCols p q).map cc = s * fromBlocks 0 1 1 0
    rw [fromCols_map, cp, cq]
    simp [s, fromCols_mul_fromBlocks]

variable {H : Subgroup (GLFlag g)} {F : GLFlag g}

def inFrame (H : Subgroup (GLFlag g)) (F : GLFlag g) : Subgroup (GLFlag g) :=
  H.comap (MulAut.conj F)

theorem mem_inFrame {x} : x ∈ inFrame H F ↔ F * x * F⁻¹ ∈ H := Iff.rfl

theorem in_frame (F : GLFlag g) {x} (hx : x ∈ H) : F⁻¹ * x * F ∈ inFrame H F := by
  simpa [mem_inFrame, mul_assoc]

theorem frame_image (H : Subgroup (GLFlag g)) (F : GLFlag g) :
    (fun x => F⁻¹ * x * F) '' (H : Set (GLFlag g)) = (inFrame H F : Set (GLFlag g)) := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ => in_frame F) (fun x hx => ?_)
  exact ⟨_, mem_inFrame.mp hx, by simp [mul_assoc]⟩

theorem Frame.orbit (h : Frame τ F) (H : Subgroup (GLFlag g)) (a) :
    Flags.orbit a H τ = Flags.orbit (a * F) (inFrame H F) 0 := by
  ext z
  constructor
  · rintro ⟨m, hm, hv⟩
    refine ⟨_, in_frame F hm, ?_⟩
    simpa [Moves, mul_assoc] using (show Moves (a*m) τ z from hv).mul h.moves
  · rintro ⟨m, hm, hv⟩
    refine ⟨_, mem_inFrame.mp hm, ?_⟩
    simpa [Moves, mul_assoc] using (show Moves _ 0 z from hv).mul h.moves.inv

theorem Frame.C_eq (h : Frame τ F) :
    (F⁻¹).val * cx (C τ) * F.val = I • signGL.val := by
  rw [Matrix.mul_assoc, h.complex, Matrix.mul_smul, ← Matrix.mul_assoc, Units.inv_mul,
    Matrix.one_mul]

section
variable [Domains]

theorem C_mem (s : SymGroup H τ) : cx (C τ) ∈ lieOf H :=
  ((Domains.lieLoc_spec s.qred.rational _).mp (Domains.sym_loc s).2).1

theorem Frame.scalar (s : SymGroup H τ) (c : ℂˣ) (F : GLFlag g) :
    ∃ x ∈ inFrame H F, x.val = (c : ℂ) • 1 := by
  refine ⟨_, in_frame F (s.mem (c,c)), ?_⟩
  have hm : (symH τ (c,c)).val = (c : ℂ) • 1 := by
    rw [Domains.symH_val s.siegel]
    simp [hMatrix]
  rw [Units.val_mul, Units.val_mul, hm, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Units.inv_mul]

theorem Frame.skew (h : Frame τ F) (s : SymGroup H τ) :
    ∃ x ∈ inFrame H F, x.val = F.valᴴ * Ω * F.val := by
  obtain ⟨x, hx, he⟩ := Frame.scalar s (-1) F
  refine ⟨_, mul_mem hx (in_frame F (s.mem deligneI)), ?_⟩
  rw [Units.val_mul, he, Units.val_mul, Units.val_mul, Domains.symH_I s.siegel, h.C_eq, h.pol]
  simp

theorem Frame.star_graded (h : Frame τ F) (s : SymGroup H τ) : StarGraded (inFrame H F) where
  closed := s.qred.closed.preimage ((regular_const.mul regular_id).mul regular_const)
  connected := by
    rw [← frame_image]
    exact s.qred.connected.image ((regular_const.mul regular_id).mul regular_const)
  grade := by
    have hm := conj_mem_lieOf_of_mapsTo (g := F⁻¹)
      (fun _ hx => (inv_inv F) ▸ in_frame F hx) (C_mem s)
    rw [inv_inv, h.C_eq] at hm
    exact ((lieOf _).toSubmodule.smul_mem_iff Complex.I_ne_zero).mp hm
  star_mem {x} hx := by
    set a := F * x * F⁻¹
    set y := twist cc a
    have hy : y ∈ H := s.qred.rational cc (.rat _) (mem_inFrame.mp hx)
    set b := F⁻¹ * y * F
    obtain ⟨c, hc⟩ := s.sim _ hy
    change a.valᴴ * Ω * y.val = _ at hc
    obtain ⟨u, hu, he⟩ := Frame.scalar s c F
    obtain ⟨j, hj, je⟩ := h.skew s
    have ex : F.val * x.val = a.val * F.val := congrArg Units.val (show F*x = a*F by simp [a])
    have ey : F.val * b.val = y.val * F.val := congrArg Units.val (show F*b = y*F by simp [b, mul_assoc])
    have eq : star x * j * b = u * j := by
      apply Units.ext
      change x.valᴴ * j.val * b.val = u.val * j.val
      rw [je, he]
      calc
        _ = (F.val * x.val)ᴴ * Ω * (F.val * b.val) := by simp [Matrix.mul_assoc]
        _ = F.valᴴ * (a.valᴴ * Ω * y.val) * F.val := by simp [ex, ey, Matrix.mul_assoc]
        _ = _ := by rw [hc]; simp
    rw [← (inFrame H F).mul_mem_cancel_right hj, ← (inFrame H F).mul_mem_cancel_right
      (show b ∈ _ from in_frame F hy), eq]
    exact mul_mem hu hj

theorem Frame.closed [TangentTheory] (h : Frame τ F) (s : SymGroup H τ) (a) :
    ZClosed (Flags.orbit a H τ) := by
  rw [h.orbit]; exact (h.star_graded s).closed_orbit _

theorem Frame.chart [TangentTheory] (h : Frame τ F) (s : SymGroup H τ) :
    Flags.orbit F⁻¹ H τ = (P (inFrame H F) : Set (Mat g)) := by
  rw [h.orbit, inv_mul_cancel]
  exact (h.star_graded s).plane

end

/-- Intertwining complex structures transports graphs. -/
theorem moves_of_complex {a : GLFlag g} (h : IsSiegel τ) (hz : IsSiegel z)
    (he : a.val * cx (C τ) = cx (C z) * a.val) : Moves a τ z := by
  have hp : cx (C z) * Flags.image a τ = -I • Flags.image a τ := by
    change cx (C z) * (a.val * Flags.graph τ) = _
    rw [← Matrix.mul_assoc, ← he, Matrix.mul_assoc, C_graph h, Matrix.mul_smul]
    rfl
  have hw : W z * Flags.image a τ = 0 := by
    ext i j
    have hu : W z *ᵥ (Flags.image a τ).col j = 0 :=
      hz.W_mulVec_eq_zero.mpr (funext fun k => congrArg (fun X => X k j) hp)
    exact congrFun hu i
  rw [← panes, W, fromCols_mul_fromRows, Matrix.one_mul] at hw
  exact act_graph.mpr (eq_neg_of_add_eq_zero_right hw)

theorem loc_orbit [Domains] (s : SymGroup H τ) : loc (lieLoc H) ⊆ Flags.orbit 1 H τ := by
  intro z hz
  obtain ⟨a, ha, _, he⟩ := Domains.sym_transitive s hz
  refine mem_orbit_one.mpr ⟨_, Subgroup.commutator_le_self _ ha,
    moves_of_complex s.siegel hz.1 ?_⟩
  rw [← Domains.symH_I s.siegel, ← Domains.symH_I hz.1]
  exact congrArg Units.val (mul_inv_eq_iff_eq_mul.mp (congrFun he deligneI))

theorem symm_orbit (s : SymGroup H τ) (hz : z ∈ Flags.orbit 1 H τ) : z.IsSymm := by
  obtain ⟨a, ha, hv, rfl⟩ := mem_orbit_one.mp hz
  set z := act a τ
  have e : a.val * Flags.graph τ = Flags.graph z * Flags.top a τ := hv.image_eq
  obtain ⟨c, hc⟩ := s.sim _ ha
  have eq : (Flags.top a τ)ᵀ * (z-zᵀ) * Flags.top a τ = 0 := by
    calc
      _ = (Flags.graph z * Flags.top a τ)ᵀ * Ω * (Flags.graph z * Flags.top a τ) := by
        rw [← lag]; simp [Matrix.mul_assoc]
      _ = (Flags.graph τ)ᵀ * (a.valᵀ * Ω * a.val) * Flags.graph τ := by
        rw [← e]; simp [Matrix.mul_assoc]
      _ = 0 := by rw [hc, Matrix.mul_smul, Matrix.smul_mul, lag, s.siegel.1.eq]; simp
  have ht : IsUnit (Flags.top a τ)ᵀ := (isUnit_iff_isUnit_det _).mpr
    ((det_transpose (Flags.top a τ)) ▸ admissible_iff.mp hv)
  exact (sub_eq_zero.mp (ht.mul_right_eq_zero.mp
    ((show IsUnit _ from hv).mul_left_eq_zero.mp eq))).symm

private theorem opposite {u : GLFlag g} (hu : Moves u (0 : Mat g) 0) :
    let v := flipGL * twist cc u * flipGL
    ∃ x : Mat g, Moves v 0 x ∧
      Commute (lower x * v).val signGL.val := by
  intro v
  obtain ⟨a,b,c,d,e⟩ := blocks u.val
  rw [moves_fix e] at hu
  have hc : c = 0 := by
    simpa [show extendM (R := ℂ) c = c from rfl] using hu
  subst c
  obtain ⟨a', c', d', e'⟩ : ∃ a' c' d' : Mat g, v.val = fromBlocks a' 0 c' d' := by
    change ∃ _ _ _, fromBlocks 0 1 1 0 * u.val.map cc * fromBlocks 0 1 1 0 = _
    refine ⟨d.map cc, b.map cc, a.map cc, ?_⟩
    simp [e, fromBlocks_map, fromBlocks_multiply]
  have hv := (isUnit_iff_isUnit_det _).mp v.isUnit
  rw [e', det_fromBlocks_zero₁₂] at hv
  let x := -(c' * a'⁻¹)
  have hz : x * a' = -c' := by
    rw [Matrix.neg_mul, Matrix.mul_assoc, nonsing_inv_mul _ (IsUnit.mul_iff.mp hv).1, Matrix.mul_one]
  refine ⟨x, act_of_image_eq (w := a') ?_, ?_⟩
  · simp [Flags.image, Flags.graph, e', fromBlocks_mul_fromRows, hz]
  · rw [Units.val_mul, lower_val, e', fromBlocks_multiply]
    simp [Commute, SemiconjBy, signGL, hz, fromBlocks_multiply]

variable [Domains] [TangentTheory]

theorem orbit_loc (s : SymGroup H τ) (hz : IsSiegel z) (ho : z ∈ Flags.orbit 1 H τ) :
    z ∈ loc (lieLoc H) := by
  obtain ⟨F, h⟩ := frame s.siegel
  obtain ⟨R, hR⟩ := frame hz
  have hG := h.star_graded s
  obtain ⟨a, ha, hmove⟩ := mem_orbit_one.mp ho
  change Moves a τ z at hmove
  obtain ⟨x, hx, hcomm⟩ := opposite ((h.moves.inv.mul hmove.inv).mul hR.moves)
  let b := twist cc a⁻¹
  have hb : b ∈ H := s.qred.rational _ (.rat _) (H.inv_mem ha)
  have he : flipGL * twist cc (F⁻¹ * a⁻¹ * R) * flipGL = F⁻¹ * b * R := by
    have : (flipGL (g := g)) * flipGL = 1 := mul_inv_cancel _
    rw [twist_mul, twist_mul, twist_inv, h.conjugate, hR.conjugate]
    simp [b, mul_assoc, this]
  rw [he] at hx hcomm
  have hx' : x ∈ P (inFrame H F) := by
    change x ∈ (P (inFrame H F) : Set (Mat g))
    rw [← h.chart s]
    exact ⟨_, H.mul_mem hb ha, by simpa [Moves, mul_assoc] using hx.mul (hR.moves.inv.mul hmove)⟩
  let t := lower x * (F⁻¹ * b)
  have ht : F * t ∈ H := by
    simpa [t, mul_assoc] using H.mul_mem (mem_inFrame.mp (hG.lower_mem.mpr hx')) hb
  have ec : (t.val * R.val) * signGL.val = signGL.val * (t.val * R.val) := by
    rw [← Units.val_mul, show t*R = _ from mul_assoc _ _ _]
    exact hcomm.eq
  have he' : t.val * cx (C z) = (I • signGL.val) * t.val := by
    apply R.isUnit.mul_right_cancel
    rw [Matrix.mul_assoc, hR.complex, Matrix.mul_smul, ← Matrix.mul_assoc, ec,
      Matrix.mul_assoc (I • _), Matrix.smul_mul]
  have hc : (t⁻¹).val * (I • signGL.val) * t.val = cx (C z) := by
    rw [Matrix.mul_assoc, ← he', ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  refine ⟨hz, (Domains.lieLoc_spec s.qred.rational _).mpr ⟨?_, hz.infSp⟩⟩
  rw [← hc, show t.val = (t⁻¹⁻¹).val by rw [inv_inv]]
  refine conj_mem_lieOf_of_mapsTo ?_ ((lieOf _).smul_mem I hG.grade)
  intro y hy
  simpa [mul_assoc] using H.mul_mem (H.mul_mem (H.inv_mem ht) (mem_inFrame.mp hy)) ht

theorem germ (s : SymGroup H τ) :
    ∀ᶠ z in 𝓝 τ, z ∈ loc (lieLoc H) ↔ z ∈ Flags.orbit 1 H τ := by
  filter_upwards [s.siegel.eventually] with z hz
  exact ⟨fun hm => loc_orbit s hm, fun ho => orbit_loc s (hz (symm_orbit s ho)) ho⟩

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Cell

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

theorem FlagClosureTheory.assemblyStep [Domains] [Groups.TangentTheory] :
    FlagClosureTheory where
  closed s a := by
    obtain ⟨_, h⟩ := Cell.frame s.siegel
    exact h.closed s a
  subset := Cell.loc_orbit
  germ := Cell.germ

end OAI.NumberTheory.Transcendence.MixedTate.Jets
