module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Quill
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kin
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.PeelAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.Emit
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.RedExact

/-!
# Self-peel for quills
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r : Reed A) {X : B.R.N}

open Topology Filter
variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [T.ProductLaws] [r.M.R.IsDense] [r.M.R.FormComplete] [r.Stamped]
variable {c : Backdrop T} {P : (c.seat A).Peeler}

theorem quill_generated {d : (duo T).pred X} {k : ℝ} (hd : T.SlopeLower r.y d k)
    (p : Profile T.K) {w : NNReal} (hw : p.mass ≤ w) (hk : p.mass ≤ w + k) :
    r.quill c (r.red p d) w =
      c.emit A r.x r.y d w ⊓ r.quill c (r.slot p X) w := by
  rw [quill_nonneg, quill_nonneg, c.emit_eq A (w := w) w.prop d]
  change _ = nib c A (T.fromAxis r.x (r.sec w d)) ⊓ _
  rw [← nib_sup]
  congr 1
  apply (T.axis r.x).injective
  rw [RawPP.Hom.app_sup, r.axis_load _ (r.woven_red p d), r.axis_load _ (r.woven_slot p X),
    r.stamp_generated hw hd hk, sec, A.axis_fromAxis_Γ r.ne]

variable (C : P.Calculus) (F : Profile c.sky.G)

abbrev Sticky (P : (c.seat A).Peeler) (x : r.Pan X) : Prop :=
  P.Rel F (r.quill c x) (r.quill c x)

include C

theorem sticky_limit {a : ℕ → r.Pan X} {x : r.Pan X} (l : Tendsto a atTop (𝓝 x))
    (ha : ∀ n, r.Woven (a n)) (hx : r.Woven x)
    (h : ∀ n, r.Sticky F P (a n)) :
    r.Sticky F P x := by
  apply C.approx
  intro ε hε
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp l ε hε).exists
  refine ⟨_, _, h n, Eventually.of_forall fun w => ?_⟩
  have t := (r.dist_quill c (ha n) hx w).trans hn.le
  rw [dist_eq_rdist] at t
  exact ⟨(gap_le_rdist _ _).trans (by rwa [rdist_comm]), (gap_le_rdist _ _).trans t⟩

variable [LevelSourceAPI] [LengthComplete B.R.G]

theorem sticky_slot (p : Profile c.sky.G) (X) :
    r.Sticky F P (r.slot (inflate c.q p) X) := by
  refine C.mono (C.slot F p (B.R.ofN X)) ?_ ?_
  · have h : r.slot (inflate c.q (F + p)) X ≤ r.slot (inflate c.q p) X := by
      rw [inflate_add]
      exact r.L.slot_anti _ le_add_self
    filter_upwards [eventually_ge_atTop 0] with w hw
    have a := r.quill_anti c (r.woven_slot _ X) (r.woven_slot _ X) h (⟨w,hw⟩ : NNReal)
    exact a.trans (r.quill_slot c (F+p) ⟨w,hw⟩ X).le
  · filter_upwards [eventually_ge_atTop 0] with w hw
    exact (r.quill_slot c p ⟨w,hw⟩ X).ge

variable (E : c.PeelsSections A P)
include E

theorem sticky_red_lower (p : Profile c.sky.G)
    {d : (duo T).pred X} {k : ℝ} (hd : T.SlopeLower r.y d k) :
    r.Sticky F P (r.red (inflate c.q p) d) := by
  let q := inflate c.q p
  have h : ∀ᶠ w in atTop, r.quill c (r.red q d) w =
      (c.emit A r.x r.y d ⊓ r.quill c (r.slot q X)) w := by
    filter_upwards [eventually_ge_atTop q.mass, eventually_ge_atTop (q.mass - k)]
      with w hw hk
    exact r.quill_generated hd q (w := ⟨w,q.mass_nonneg.trans hw⟩)
      hw (sub_le_iff_le_add.mp hk)
  exact C.mono (C.inf (E.rel r.ne d F) (r.sticky_slot C F p X))
    (h.mono fun _ t => t.le) (h.mono fun _ t => t.ge)

theorem sticky_red (p : Profile c.sky.G) (d : (duo T).pred X) :
    r.Sticky F P (r.red (inflate c.q p) d) := by
  obtain ⟨a,l,_,slope,_⟩ := HaveVertical.canSmooth T r.y X
  have t := (r.continuous_red.tendsto (inflate c.q p,d)).comp
    (tendsto_const_nhds.prodMk_nhds (l d))
  exact r.sticky_limit C F t (fun _ => r.woven_red _ _) (r.woven_red _ _)
    (fun n => r.sticky_red_lower C F E p (slope n d))

theorem sticky_pan {m : Motif T X} (h : Permitted c.q ⊤ m) :
    r.Sticky F P (r.pan m) := by
  induction m with
  | red =>
    rw [pan_red]
    obtain ⟨p,rfl⟩ := h.1
    exact r.sticky_red C F E p _
  | meet m n i j =>
    rw [pan_meet, Sticky, r.quill_inf c (r.woven_pan m) (r.woven_pan n)]
    exact C.sup (i h.1) (j h.2)
  | join m n i j =>
    rw [pan_join]
    let p := m.extent ⊔ n.extent
    have k : ∀ᶠ w in atTop, r.quill c (r.pan m ⊔ r.pan n) w =
        (r.quill c (r.pan m) ⊓ r.quill c (r.pan n)) w := by
      filter_upwards [eventually_ge_atTop p.mass] with w hw
      exact r.quill_sup c (w := ⟨w,p.mass_nonneg.trans hw⟩) hw
        ((r.fits_pan m).mono le_sup_left) ((r.fits_pan n).mono le_sup_right)
    exact C.mono (C.inf (i h.1) (j h.2)) (k.mono fun _ t => t.le) (k.mono fun _ t => t.ge)

theorem sticky_local {x : r.Pan X} (h : r.Local c.q x) : r.Sticky F P x := by
  obtain ⟨a,ha,l,_⟩ := h.approx
  exact r.sticky_limit C F l (fun n => r.woven_pan (a n)) h.woven
    fun n => r.sticky_pan C F E (ha n)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
