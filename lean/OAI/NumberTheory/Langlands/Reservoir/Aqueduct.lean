module
public import OAI.NumberTheory.Langlands.Reservoir.ReservoirTip
public import OAI.NumberTheory.Langlands.Cuts.Chute
public import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.Wires.WindowTorque
import OAI.NumberTheory.Langlands.Wires.WindowPeriod
import OAI.NumberTheory.Langlands.PriceRay

/-! Extending a raw panel assignment exactly, given cuffs at shorter widths. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open Depths DG _root_.CategoryTheory Filter Topology
open scoped Ac

variable {I : Type} (U : UFrame I) (P : I → Cloud) (w : Width)
  [Serre.Available.{0}] [Brew]

/-- Raw attachment in a stable dg category. -/
abbrev Feed (E : DGCat.{0}) [Stable E] := U.Mine P w E.triCat.ac

variable {U P w} {E : DGCat.{0}} [Stable E]
  (m : Feed U P w E) (Q : Price E.triCat)

abbrev Feed.top (X : (U.brew P).N) : E.Obj := E.triCat.unpack (m.obj X)

abbrev Feed.valve (X Y) (f : U.Shaft P X Y) : m.top X ⟶ m.top Y := (m.send X Y f).untri

/-- The reduction q behaves as a quotient by (the picture of) a period. -/
@[expose] def Flows (d : ℝ) (X) {T : E.Obj} (q : m.top X ⟶ T) : Prop :=
  ∃ f, (U.brew P).W.Period (U.bmat P X X f) d ∧ Q.Sluice (m.valve X X f) q


structure Fed (p : ℝ) (z : ℂ) : Prop where
  band : ∀ᶠ r in 𝓝 p, ∀ X, Q.Ioc r (r+1) (m.top X)
  charge (X) : Q.Z (m.top X) = (U.brew P).W.rank X • z
  test (d : Width) : d ≤ w → ∀ X, ∃ (T : E.Obj) (q : m.top X ⟶ T),
    Flows m Q d X q ∧ Q.Z T = ((d : ℝ) / w) • Q.Z (m.top X)

variable {m Q} {p : ℝ} {z : ℂ} (s : Fed m Q p z)

namespace Fed

include s in
private theorem torque :
    ∀ᶠ r in 𝓝 p, (U.brew P).W.TorqueTest Q m.gen ((w : ℝ)⁻¹ • z) r := by
  filter_upwards [s.band] with r hr
  refine ⟨hr, ?_, ?_⟩
  · intro X
    refine (s.charge X).trans ?_
    rw [Wires.len_pane, max_eq_left w.2.le, smul_smul]
    rw [mul_comm (w : ℝ), mul_inv_cancel_right₀ w.2.ne']
  intro δ hδ
  let d : Width := ⟨min δ w, lt_min hδ w.2⟩
  have h : d ≤ w := min_le_right δ (w : ℝ)
  refine ⟨d, h, d.2, min_le_left .., fun X ↦ ?_⟩
  obtain ⟨T, q, ⟨f, hf, t⟩, e⟩ := s.test d h X
  refine ⟨X, U.shaft P w X X f, hf.pane_exact _ h, ?_⟩
  intro A g u
  rw [m.map_shaft] at u
  rw [Price.r, (t r (hr X)).cone_charge u, e, s.charge, Wires.len_pane, max_eq_left d.2.le]
  simp only [turnIm_smul, div_eq_mul_inv]
  exact le_of_eq (by ring)

include s in
private theorem build :
    ∃ F : AF (basin U P w) (Q.heart p), F.Exact ∧
      Nonempty (m.gen.Agrees (F.seq (Q.heartIncl p))) ∧
      ∀ M, Q.Z (F M).1 = len _ M • z := by
  obtain ⟨F, h, e, g⟩ := (U.brew P).W.torque w.2 s.torque
  refine ⟨F, h, e, fun M ↦ (g M).trans ?_⟩
  rw [smul_smul, ← div_eq_mul_inv]
  rfl


def pour : AF (basin U P w) (Q.heart p) := s.build.choose

theorem pour_exact : s.pour.Exact := s.build.choose_spec.1

theorem pour_charge (M) : Q.Z (s.pour M).1 = len _ M • z :=
  s.build.choose_spec.2.2 M

private def agrees : m.gen.Agrees (s.pour.seq (Q.heartIncl p)) :=
  s.build.choose_spec.2.1.some

variable [Db.Law] [∀ i, QLinear (P i).C]

def L : Eff U P w ⟶ E := Db.vehicle _ s.pour_exact

def compares :
    Db.up (basin U P w) ⋙ s.L.h ≅ Cuts.into s.pour := Db.vehicleUp _ _

theorem sent : Db.Sent Q.toCuts p s.L.h :=
  fun M ↦
    let e := s.compares.symm.app M
    ⟨Q.high_iso (s.pour M).2.1 e, Q.low_iso (s.pour M).2.2 e⟩

theorem up_charge (M) : Q.Z (s.L.obj ((Db.up (basin U P w)).obj M)) = len _ M • z :=
  (Q.Z_iso (s.compares.app M)).trans (s.pour_charge M)

/-- Identification on full tips. -/
def streamIso (X) : m.top X ≅ s.L.obj (full U P w X) :=
  (s.agrees.iso X).untri ≪≫ s.compares.symm.app _


theorem stream_nat (X Y) (f) :
    m.valve X Y f ≫ (s.streamIso Y).hom =
      (s.streamIso X).hom ≫ s.L.h.map (fullMap U P w X Y f) := by
  let a := U.shaft P w X Y f
  have h : m.valve X Y f ≫ (s.agrees.iso Y).untri.hom =
      (s.agrees.iso X).untri.hom ≫ (Cuts.into s.pour).map a := by
    unfold Feed.valve
    rw [← m.map_shaft]
    exact s.agrees.natural a
  unfold streamIso
  erw [Iso.trans_hom, Iso.trans_hom]
  erw [← Category.assoc, h, Category.assoc, Category.assoc]
  exact congrArg _ (s.compares.symm.hom.naturality a)


theorem chute {X Y Z : basin U P w} {f : Mor X Y} {g : Mor Y Z}
    (h : ExactA f g) (e : g.Epic) :
    Q.Chute p
      (s.L.h.map ((Db.up _).map f.cat))
      (s.L.h.map ((Db.up _).map g.cat)) := by
  obtain ⟨t, v⟩ := s.pour_exact.rightExact h e
  let i := s.compares.symm
  exact (Cuts.Chute.of_heart t v).of_iso
    (i.app X) (i.app Y) (i.app Z) (i.hom.naturality f.cat) (i.hom.naturality g.cat)

/-- Identifying the value on a narrower pane by a width reduction. -/
theorem short {d : ℝ} (k : d ≤ w) {X T} {q : m.top X ⟶ T}
    (h : Flows m Q d X q) :
    ∃ e : T ≅ s.L.obj (tip U P w k X), q ≫ e.hom =
      (s.streamIso X).hom ≫ s.L.h.map (shorten U P w k X) := by
  obtain ⟨f, t, n⟩ := h
  exact (n p (s.band.self_of_nhds X)).compare
    (s.chute (t.pane_exact _ k) ((U.brew P).W.paneDown_epic _ k X))
    (s.streamIso X) (s.streamIso X) (s.stream_nat _ _ f)

end Fed
end OAI.NumberTheory.Langlands.Reservoir
