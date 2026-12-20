module

public import OAI.NumberTheory.ShaFiniteness.Tape.Profile
import OAI.NumberTheory.ShaFiniteness.Op.CRT

/-!
# One-place move generation

Doing a move `m` cuts down the solution sections, but one can generate the new sections by a
clearing scalar plus the sections already on the move direction. Here “generate” is up to
vanishing codimension at wide widths; by prefix closure this also recovers sections at each
width exactly.

The clearing scalar has cost at most the depth times the weight of the **single** place.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness
open Stage.Obj Filter Topology OAI.NumberTheory.HeckeWeil.AR

namespace Script

variable (D : Script)

/-- Small scalar for a single-place constraint. -/
structure Clears (v : AllVPlace D.K) (d : ℝ) (f : D.R) : Prop where
  good : f.Good D.n
  scalar : f.Scalar
  ne : f ≠ 0
  cost : f.cost D.n ≤ v.2.weight * d
  divAt : f.DivAt D.n v.2.rep d

theorem exists_clears (v : AllVPlace D.K) {d} (hd : 0 ≤ d) : ∃ f, D.Clears v d f := by
  obtain ⟨f,hne,hsc,hg,hc,h⟩ :=
    Op.small_scalar (S := D.S) (G := Gate) v.2.rep D.n hd
  rw [VPlace.mk_rep] at hc
  exact ⟨f,hg,hsc,hne,hc,h⟩

end Script

variable {D : Script} {S : Square D}

namespace Square.PrefixClosed

variable {T U : S.Sections} (h : S.PrefixClosed T)
include h

theorem tendsto_comap (k : Tendsto (fun w => dist (U w) (T w)) atTop (𝓝 0)) (v) :
    Tendsto (fun w => (S.send 1 v w).comap (U w)) atTop (𝓝 (T v)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ k)
  filter_upwards [eventually_ge_atTop v] with w hw
  rw [← h hw]
  exact Hom.dist_comap_le ..

theorem recover (hle : U ≤ T) (k : Tendsto (fun w => dist (U w) (T w)) atTop (𝓝 0)) (v) :
    T v = ⨆ w, ⨆ (_ : v ≤ w), (S.send 1 v w).comap (U w) := by
  refine le_antisymm ?_ (iSup_le fun w => iSup_le fun hw =>
    ((S.send 1 v w).comap_mono (hle w)).trans_eq (h hw))
  apply le_of_tendsto (h.tendsto_comap k v)
  filter_upwards [eventually_ge_atTop v] with w hw
  exact le_iSup_of_le w (le_iSup_of_le hw le_rfl)

end Square.PrefixClosed

namespace Tape

variable (t : Tape S)

/-- The bridge sections, using for `f` a clearing scalar. -/
def bridge (B : t.Hist) (m : Move D.K t.Cut) (f : D.R) : S.Sections :=
  fun w => t.sec B m.X w ⊔ (S.send f (w - m.cost) w).map (t.sol B (w - m.cost))

variable {m : Move D.K t.Cut} {f : D.R}

theorem wc_bridge (hf : D.Clears m.v m.d f) (w) :
    w - m.cost + f.cost D.n ≤ w :=
  (add_le_add_right hf.cost _).trans_eq (sub_add_cancel ..)

/-! Two helpers also used to prove solution neutrality. -/

theorem len_bridge_of [t.Saturation] {B} (h : S.Module (t.sol B)) (hf : D.Clears m.v m.d f) (w) :
    len (t.bridge B m f w) =
      len (t.sol B (w - m.cost)) + len (t.sec B m.X w) - len (t.sec B m.X (w - m.cost)) := by
  have e : t.sol B (w - m.cost) ⊓ (S.send f (w - m.cost) w).comap (t.sec B m.X w) =
      t.sec B m.X (w - m.cost) := by
    rw [sec, Hom.comap_inf,t.comap_sat_scalar hf.good hf.scalar hf.ne (t.wc_bridge hf w), ← inf_assoc,
      inf_eq_left.mpr ((Hom.gc ..).mp (h hf.good hf.scalar (t.wc_bridge hf w)))]
    rfl
  rw [bridge,sup_comm,← e,← Hom.len_grade (S.send f (w - m.cost) w),add_sub_cancel_left]

theorem dist_bridge_of [t.Saturation] {B}
    (h : S.Module (t.sol B))
    (hf : D.Clears m.v m.d f)
    (hle : t.bridge B m f ≤ t.sol (m :: B))
    (r s : ℝ)
    (h₁ : Tendsto (fun w => len (t.sol B w) - w) atTop (𝓝 r))
    (h₂ : Tendsto (fun w => len (t.sec B m.X w) - w * len m.X) atTop (𝓝 s))
    (h₃ : Tendsto (fun w => len (t.sol (m :: B) w) - w)
      atTop (𝓝 (r - m.cost * (1 - len m.X)))) :
    Tendsto (fun w => dist (t.bridge B m f w) (t.sol (m :: B) w)) atTop (𝓝 0) := by
  have ht : Tendsto (fun w => w - m.cost) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have ht' := (((h₃.sub (h₁.comp ht)).sub h₂).add (h₂.comp ht)).add_const
    (m.cost * (1 - len m.X))
  rw [show r - m.cost * (1 - len m.X) - r - s + s + m.cost * (1 - len m.X) = 0 by ring] at ht'
  refine ht'.congr (fun w => ?_)
  rw [dist_rank_of_le (hle w), t.len_bridge_of h hf w]
  simp only [Function.comp_apply]
  ring

/-! ## Bridge API -/

variable [t.Valid]

theorem sol_shift_clears (B) (hf : D.Clears m.v m.d f) {w w'} (hw : w + m.cost ≤ w') :
    (S.send f w w').map (t.sol B w) ≤ t.sol (m :: B) w' :=
  t.sol_shift m B hf.good hf.scalar hf.divAt ((add_le_add_right hf.cost _).trans hw)

theorem bridge_le (B) (hm : t.Small m.X) (hf : D.Clears m.v m.d f) :
    t.bridge B m f ≤ t.sol (m :: B) :=
  fun _ => sup_le (t.sol_cons hm B _) (t.sol_shift_clears B hf (sub_add_cancel ..).le)

theorem len_bridge (B) (hf : D.Clears m.v m.d f) (w) :
    len (t.bridge B m f w) =
      len (t.sol B (w - m.cost)) + len (t.sec B m.X w) - len (t.sec B m.X (w - m.cost)) :=
  t.len_bridge_of (t.module_sol B) hf w

theorem neutral_bridge (B) (hf : D.Clears m.v m.d f) :
    S.Neutral (t.bridge B m f) :=
  fun w => (S.neutral _).sup (t.neutral_sec B m.X w)
    ((S.neutral _).map (S.neutral _) (S.send_integral hf.good (t.wc_bridge hf _)) (t.neutral_sol _ _))

theorem dist_bridge (B) (hm : t.Small m.X) (hf : D.Clears m.v m.d f) :
    Tendsto (fun w => dist (t.bridge B m f w) (t.sol (m :: B) w)) atTop (𝓝 0) :=
  t.dist_bridge_of (t.module_sol B) hf (t.bridge_le B hm hf) _ _ (t.sol_growth B)
    (t.sec_growth B hm) ((t.deg_cons_top hm.adm B) ▸ (t.sol_growth (m :: B)))

theorem recover_bridge (B) (hm : t.Small m.X) (hf : D.Clears m.v m.d f) (v) :
    t.sol (m :: B) v = ⨆ w, ⨆ (_ : v ≤ w), (S.send 1 v w).comap (t.bridge B m f w) :=
  (t.prefixClosed_sol _).recover (t.bridge_le B hm hf) (t.dist_bridge B hm hf) v

/-- Clearing appended moves by a single scalar (product). -/
theorem clears_append (A : t.Hist) :
    ∃ f : D.R, f.Good D.n ∧ f.Scalar ∧ f ≠ 0 ∧ f.cost D.n ≤ A.cost ∧
      ∀ (B : t.Hist) {w w'}, w + A.cost ≤ w' →
        (S.send f w w').map (t.sol B w) ≤ t.sol (A ++ B) w' := by
  induction A with
  | nil =>
    exact ⟨1, Op.good_one, Op.scalar_one', one_ne_zero, by simp,
      fun B _ _ hw => (t.module_sol B).one (by simpa using hw)⟩
  | cons m A ih =>
    obtain ⟨g,hg,hgs,hgne,hgc,h⟩ := ih
    obtain ⟨f,hf⟩ := D.exists_clears m.v m.nonneg
    refine ⟨f*g, hf.good.mul hg, hf.scalar.mul hgs, ?_, (hf.good.cost_mul_le hg).trans
      (add_le_add hf.cost hgc), ?_⟩
    · obtain ⟨u,_,_,hu,-⟩ := D.inverse_scalar hf.good.rat hf.scalar hf.ne
      intro he
      exact hgne (by rw [← one_mul g, ← hu, mul_assoc, he,mul_zero])
    intro B w w' hw
    rw [History.cost_cons] at hw
    have hv : w + History.cost A + m.cost ≤ w' := by linarith
    rw [S.send_mul hf.good hg ((add_le_add_right hf.cost _).trans hv) (add_le_add_right hgc _),
      Hom.comp_map]
    exact (Hom.map_mono _ (h B le_rfl)).trans (t.sol_shift_clears _ hf hv)

theorem clearing (B : t.Hist) :
    ∃ f : D.R, f.Good D.n ∧ f.Scalar ∧ f ≠ 0 ∧ f.cost D.n ≤ B.cost ∧
      ∀ {w w'}, w + B.cost ≤ w' → (S.send f w w').range ≤ t.sol B w' := by
  obtain ⟨f,hf,hfs,hne,hc,h⟩ := t.clears_append B
  exact ⟨f,hf,hfs,hne,hc, fun hw => by simpa [t.sol_nil] using h [] hw⟩

end Tape
end OAI.NumberTheory.ShaFiniteness
