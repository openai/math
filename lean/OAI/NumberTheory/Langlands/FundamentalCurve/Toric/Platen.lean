module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Instrument
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Wheel.Steer
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Cell
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSMove
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSMetric

/-!
# Running a comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open scoped Ac Reg

variable {B : Base} [Coherent B.R] [NeutralTensor B.R] {G : Type} [Finite G]
variable {s : Spin} {H : Axes B.R} {S : SectorRay B G} {cen : Fin s.d → ℚ}
variable [Fintype s.posn]

/-- Split shelf with annual settings. -/
structure Platen (s : Spin) [Fintype s.posn] (H : Axes B.R)
    (S : SectorRay B G) (cen : Fin s.d → ℚ) where
  alive : Alive (s.shelf (H s.A) S (fun i => cen i))
  wheel : Wheel s.posn (⟨_,alive⟩ : Reg B.R)
  spoke i : wheel.spoke i = s.stamp (H s.A) i

namespace Platen
open BS

variable (p : Platen s H S cen) (j : Instrument B.R s)

abbrev reg : Reg B.R := ⟨_,p.alive⟩

private lemma ink :
    p.wheel.steer j.shift.ink =
      ind (A := p.reg ⊗ᵣ j.chime.a ⊗ᵣ j.watch) (j.drum.marked (H s.A)) := by
  have h :
      j.shift.ink = (fun i => BS.ind (j.drum.K i)) := by
    funext i
    rw [Shift.ink, ind_left, mv_ind]
    rfl
  rw [h, Wheel.steer_ind]
  simp only [Wheel.spin, p.spoke, Drum.marked, Finset.sup_eq_iSup, Finset.mem_univ,
    iSup_pos]

local notation "Rel" => sameRow (d := s.d) (k := s.k)

private lemma invoice (q : Nat.Primes)
    (D : Device B.R Rel) (c : ℝ)
    {A : Reg B.R} (Y : Fleet Rel A) :
    j.shift.invoice p.wheel (B.prime q) s.T D ((j.chime.cell.x.scale j.amp).scale c)
        Y (s.massInv/c) =
    Bill (H s.A) S q cen j.drum D.b c A.b Y.raw := by
  let f := Y.tensor ((0 : Fleet Rel p.reg).tensor
    (((j.chime.cell.x.scale j.amp).scale c).tensor (0 : Fleet Rel j.watch)))
  have h : f.raw = (fun i => (Y.raw i).tensor
      ((((j.drum.f i).scale c).cyl j.watch.b.gen).lcyl p.reg.b.gen)) := by
    funext i
    simp only [f, Fleet.raw, Fleet.tensor_apply, Fleet.zero_apply]
    rw [tensor_s, zero_tensor_s, tensor_zero_s]
    rfl
  simp only [Shift.invoice, BS.tax, p.ink, ind_left, add_s, scale_s, Device.put]
  rw [h]
  rfl

variable {j} {l : Lens} {ε : ℝ} {q : Nat.Primes}

lemma funded (g : j.Plays H l ε) (m : Masted s (H s.A) S q) :
    j.shift.Funded p.wheel (B.prime q) s.T j.chime.cell (s.massInv*j.amp) (1/s.u) where
  nonneg := mul_nonneg (by unfold Spin.massInv; positivity) g.pos.le
  fixes := g.fixes
  eligible l u hl hu := by
    obtain ⟨b,k,h⟩ := m cen j.drum g.drum l u hl hu
    refine ⟨⟨b,k⟩, ?_⟩
    intro r hr lo hi A Y y
    have z := g.pos
    let c := r * j.chime.cell.lo
    have e : c = r / j.amp := by unfold c; rw [g.lo, div_eq_mul_inv]
    have t : 0 < c := hl.trans_le lo
    have pass := h c lo
      ((mul_le_mul_of_nonneg_left g.good.legal.le hr.le).trans hi)
      A.b A.alive Y.raw Y.allowed y.range (fun i => by
        have h0 := y.center i
        rw [mean, Score.nmean, div_eq_zero_iff] at h0
        exact h0.resolve_right A.rk_pos.ne')
    rw [show s.massInv*j.amp/r = s.massInv/c by rw [e]; field_simp,
      show j.chime.cell.x.scale r = (j.chime.cell.x.scale j.amp).scale c by
        rw [Fleet.scale_scale _ z.le t.le, e, div_mul_cancel₀ _ z.ne'],
      invoice]
    exact pass

lemma hit [(B.prime q).canSpec.Good] (ec : Echo B.R)
    (g : j.Plays H l ε) (m : Masted s (H s.A) S q)
    (k : p.wheel.Season (B.prime q) s.T) :
    ∃ e, Signed (s := s) e ∧
      ∀ n ≤ l.n, Toric.tax (B.prime q) s.T
        ((s.shelf (H s.A) S (fun i => cen i)).tensor j.sensor.band.b)
        (Score.ind (j.sensor.brand H e n)) ≤ ε := by
  obtain ⟨i,j',ne,h⟩ := ec k g.size g.good g.time (p.funded g m)
  obtain ⟨e,z,t⟩ := g.targets i j' ne
  refine ⟨e,z,?_⟩
  intro n hn
  obtain ⟨_,b,wit⟩ := t n hn
  have a := (h n _ _ wit).trans b
  rw [Wheel.cost, Wheel.steer_ind] at a
  have eq : j.sensor.brand H e n = p.wheel.spin (fun i => j.reading (key e i ^ n)) := by
    simp only [Sensor.brand, Wheel.spin, p.spoke, Finset.sup_eq_iSup, Finset.mem_univ, iSup_pos]
    rfl
  rw [eq]
  exact a

end Platen
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
