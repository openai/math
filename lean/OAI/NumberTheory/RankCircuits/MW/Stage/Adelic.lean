/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Stage.Ship
public import OAI.NumberTheory.RankCircuits.MW.Desk.Align

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Square Square.Curve
open scoped Square.CastFees

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Stage
open Tariff
open scoped Bounds

variable {z : Station} (S : Stage z)
variable [PlaceAPI]
variable [SQ.Passage]


abbrev sv (a : z.k.K) : S.V.End := z.ver S.s (z.scalar a)

theorem sv_mul {a b} (pa : S.Lite a) (pb : S.Lite b) :
    S.sv (a*b) = (S.sv a).comp (S.sv b) := by
  unfold sv
  rw [z.scalar_mul,z.ver_mul S.live pa.cheap pb.cheap]

theorem sv_zero : S.sv 0 = 0 := by rw [sv,z.scalar_zero,z.ver_zero S.live]
theorem sv_one : S.sv 1 = Hom.id _ := by rw [sv,z.scalar_one,z.ver_one S.live]

open scoped Classical in
def scalarIso (a : z.k.K) : S.V.Aut :=
  if h : a ≠ 0 ∧ z.price (z.scalar a) ≤ z.u.v then
    ⟨S.sv a, z.ver_scalar_bijective S.live (by trop only [h.2]) h.1⟩
  else 1

@[legal] theorem legal_scalarIso : Legal S.scalarIso := by unfold scalarIso; legal

theorem scalarIso_hom {a} (pa : S.Lite a) (n : a ≠ 0) : (S.scalarIso a).hom = S.sv a := by
  rw [scalarIso, dite_eq_left ⟨n, by trop only [pa.price]⟩]

theorem scalarIso_inv {a} (pa : S.Lite a) (n : a ≠ 0) :
    (S.scalarIso a).symm.hom = S.sv (a⁻¹) := by
  have e : (S.scalarIso a).hom.comp (S.sv (a⁻¹)) = Hom.id _ := by
    rw [S.scalarIso_hom pa n, ← S.sv_mul pa pa.inv,
      show a*a⁻¹ = 1 by standardize with n; exact mul_inv_cancel₀ n,S.sv_one]
  ext x
  apply (S.scalarIso a).apply_inj.mp
  rw [Iso.apply_symm_apply, ← Hom.comp_apply, e, Hom.id_apply]

theorem scalarIso_one : S.scalarIso 1 = Iso.refl _ :=
  Iso.hom_injective <| (S.scalarIso_hom S.lite_one (by standardize; simp)).trans S.sv_one

open scoped Classical in
/-- Scalar for frame change at tariff D. -/
@[internal] def pivot {k : NF} (D : Tariff k) : k.K :=
  if D = arch D.deg then 1
  else ★(Classical.epsilon fun a : k.K => a ≠ 0 ∧
    (Divisor.arch D.deg - D + Divisor.arch (adelicCost k.K)).Cost a)

theorem pivot_spec (D : Tariff z.k) :
    pivot D ≠ 0 ∧ (arch D.deg - D + arch (hurdle z.k)).Cost (pivot D) := by
  rw [pivot]
  split
  next eq =>
    rw [←eq,sub_self,zero_add]
    exact ⟨by standardize; simp, cost_one.mono (arch_nn (hurdle_bounds z).1)⟩
  standardize
  exact Classical.epsilon_spec (Divisor.small _ (by simp))

theorem pivot_lite {D} (d : S.Modest D) : S.Lite (pivot D) :=
  (((Modest.arch d.amount).sub d).add S.spare_hurdle.modest).lite (pivot_spec D).2

theorem pivot_back (D : Tariff z.k) :
    ∃ R, S.Spare R ∧ (D - arch D.deg + R).Cost (pivot D)⁻¹ := by
  let T := arch D.deg - D + arch (hurdle z.k)
  refine ⟨T - prin (pivot D), ⟨sub_nonneg.mpr ((pivot_spec D).2.prin_le (pivot_spec D).1), ?_⟩, ?_⟩
  · simpa [T,amount] using S.hurdle_tiny
  · refine (cost_prin _).mono ?_
    have e : D - arch D.deg + (T - prin (pivot D)) =
        -prin (pivot D) + arch (hurdle z.k) := by dsimp [T]; abel
    rw [e, prin_inv]
    exact le_add_of_nonneg_right S.spare_hurdle.nn

/-- Adelic bundle charged in the Desk. -/
def adel (D : Tariff z.k) : S.D.Label S.V :=
  ⟨_, S.k.body S.s (S.band D), S.scalarIso (pivot D)⟩

@[legal] theorem legal_adel : Legal S.adel := by unfold adel; legal

theorem adel_arch (t) : S.adel (arch t) = S.arc (t/z.n) := by
  simp [adel,arc,band,pivot,S.scalarIso_one]

theorem adel_zero : S.adel 0 = S.base := by simpa using S.adel_arch 0

open Desk

theorem reframe (D : Tariff z.k) :
    (S.adel D).Flow (S.arc (S.band D)) (S.scalarIso (pivot D)) :=
  Label.structural _ (S.adel D).a.arrow_id (by simp [adel,arc])

theorem unframe (D : Tariff z.k) :
    (S.arc (S.band D)).Flow (S.adel D) (S.scalarIso (pivot D)).symm :=
  Label.structural _ (S.adel D).a.arrow_id (by simp [adel,arc])

variable {D E R : Tariff z.k}

theorem adel_flow (d : S.Modest D) (e : S.Modest E) (r : S.Spare R)
    {M} (h : Ship (E-D+R) M) :
    (S.adel D).Flow (S.adel E) (z.ver S.s M) := by
  let P := (pivot E) • M
  let Q := (pivot D)⁻¹ • P
  have mc := ((e.sub d).add r.modest).cheap h
  have ps : Ship (arch E.deg - D + (R + arch (hurdle z.k))) P :=
    (h.smul (pivot_spec E).2).mono (by apply le_of_eq; abel)
  have pc := (((Modest.arch e.amount).sub d).add
    (r.add S.spare_hurdle).modest).cheap ps
  obtain ⟨T,t,w⟩ := S.pivot_back D
  have qs : Ship (arch (E.deg-D.deg) + (R + arch (hurdle z.k) + T)) Q :=
    (ps.smul w).mono (by rw [arch_sub]; apply le_of_eq; abel)
  have s := (r.add S.spare_hurdle).add t
  have qc := ((Modest.arch (by simpa [amount] using (e.sub d).amount)).add s.modest).cheap qs
  have f : (S.arc (S.band D)).Flow (S.arc (S.band E)) (z.ver S.s Q) := by
    refine arc_ship (by trop only [d.band]) (by trop only [e.band]) ?_ qc s qs
    rw [band,band,sub_div,add_sub_cancel,sub_self,mul_zero]; trop
  have q : z.ver S.s Q = (S.scalarIso (pivot E)).hom.comp
      ((z.ver S.s M).comp (S.scalarIso (pivot D)).symm.hom) := by
    have ec := (S.pivot_lite e).cheap
    have dc := (S.pivot_lite d).inv.cheap
    rw [S.scalarIso_hom (S.pivot_lite e) (pivot_spec E).1,
        S.scalarIso_inv (S.pivot_lite d) (pivot_spec D).1]
    dsimp [Q,P]
    rw [← z.matrix_mul_scalar, z.ver_mul S.live pc dc, z.ver_smul S.live ec mc]
    ext; simp [sv]
  rw [q] at f
  have w := (S.unframe E).comp (f.comp (S.reframe D))
  apply (congrArg ((S.adel D).Flow (S.adel E)) ?_).mp w
  ext; simp

theorem scalar_flow (d : S.Modest D) (e : S.Modest E) (r : S.Spare R)
    {a} (h : (E-D+R).Cost a) :
    (S.adel D).Flow (S.adel E) (S.sv a) :=
  S.adel_flow d e r (Ship.scalar h)

theorem relax_flow (d : S.Modest D) (e : S.Modest E) (r : S.Spare R) (h : D ≤ E+R) :
    (S.adel D).Flow (S.adel E) (Hom.id _) := by
  rw [← S.sv_one]
  exact S.scalar_flow d e r
    (cost_one.mono (by rw [sub_add_eq_add_sub]; exact sub_nonneg.mpr h))

theorem inc_flow (d : S.Modest D) (e : S.Modest E) (h : D ≤ E) :
    (S.adel D).Flow (S.adel E) (Hom.id _) :=
  S.relax_flow d e S.spare_zero (by rwa [add_zero])

end Stage
end OAI.NumberTheory.RankCircuits.MW
