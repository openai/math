module

public import OAI.NumberTheory.Langlands.LatticeModifications.EagleBerth
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Coffer

/-!
# Loading the mixed counter

Depositing bounded-depth fees obtained in a plain unary chamber
over the joint labels. If these have controlled cost relative to
a width direction already on that chamber, they keep this on the
summit. The same horizontal direction on the mixed counter can
be used to pay for script directions.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Summit

open Wall Supply ClockData Peak AG _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {t : EaglePath s} {Ω : Set (Offset S.n K)}
  {F G J : Face} {σ : Summit t Ω}
  {f : Feather s F} {d : F → ℚ} {i : σ.F.I}

local notation "m" => σ.mount f d i

lemma inlet_fits (h : (m).Q.Healthy) {x y : G → ℝ} {r : ℝ}
    (hxy : ∀ j, |r * x j| ≤ y j) :
    (m).Q.dir.cone.Fits (r • (m).Q.hor ((m).inlet G x)) ((m).Q.hor ((m).inlet G y)) := by
  refine h.fits_hor ?_
  have mono : Monotone ((m).inlet G (A := ℝ)) :=
    fun a b hab => sub_nonneg.mp (by rw [← map_sub]; exact (m).inlet_nonneg (sub_nonneg.mpr hab))
  have lo : -(r • x) ≤ y := fun j => (neg_le_abs _).trans (hxy j)
  have hi : r • x ≤ y := fun j => (le_abs_self _).trans (hxy j)
  replace lo := mono lo
  replace hi := mono hi
  rw [map_smul] at hi
  rw [map_neg,map_smul] at lo
  exact fun j => abs_le.mpr ⟨neg_le.mp (lo j),hi j⟩

variable {Z : σ.A.Rig} {u : Z.Dock (σ.X i)}

lemma dock_ok (pcy : σ.A.bunker.Policy) : u.transplant.OK :=
  u.phi.ok (σ.day i).good.toRegular (pcy.day Z).good.toRegular

variable {n : ℕ+}

/-- A coffer purchased through the joint dock. -/
def Loaded (u : Z.Dock (σ.X i)) (e : VDivR Z.farm.param) (c : (m).Q.Coffer n) : Prop :=
  c.price = u.transplant.fee e

lemma exists_loaded (h : (m).Q.Healthy) (g : u.transplant.OK) {e}
    (he : VDivR.Eff e) (he' : VDivR.Eff ((n:ℕ) • VDivR.scalar Z.farm.param - e)) :
    ∃ c : (m).Q.Coffer n, Loaded u e c := by
  have h₁ := g.eff he'
  rw [map_sub,map_nsmul,u.scalar] at h₁
  exact Counter.Coffer.exists_coffer h (g.eff he) h₁

namespace Loaded

-- No local notation in variable commands
variable {a b c : (σ.mount f d i).Q.Coffer n} {e e' e'' : VDivR Z.farm.param}

lemma affordable (h : (m).Q.Healthy) (g : u.transplant.OK) (ha : Loaded u e a)
    {x : G → ℝ} (hx : 0 ≤ x) {r : ℝ} (hr : 0 ≤ r)
    (paid : Z.farm.hrz (t.air.arrange (f.cover G x)) - r • Z.farm.cl e ∈ Z.farm.special.gd.weak) :
    (m).Q.dir.cone.Le (r • (m).Q.desk.v a.v) ((m).Q.hor ((m).inlet G x)) := by
  refine h.le_hor_v ((m).inlet_nonneg hx) hr ?_
  rw [Airspace.mount_inlet]
  have eq : (m).Q.costs.eCost a.v = _ := ha
  rw [eq]
  change (σ.X i).farm.hrz _ - r • (σ.X i).farm.cl (u.transplant.fee e) ∈
      (σ.X i).farm.special.gd.weak
  rw [g.cl,← u.pull_hrz σ.solid.high,← map_smul,← map_sub]
  exact GD.weak_pull _ paid

lemma add (h : (m).Q.Healthy) (ha : Loaded u e a) (hb : Loaded u e' b)
    (hc : Loaded u e'' c) (eq : e'' = e + e') :
    c.v = a.v + b.v ∧ a.w = c.w + b.v := by
  refine Counter.Coffer.share h ?_
  unfold Loaded at *
  rw [ha,hb,hc,eq,map_add]
  rfl

lemma apart (g : u.transplant.OK) (ha : Loaded u e a) (hb : Loaded u e' b)
    (he : VDivR.Eff e) (he' : VDivR.Eff e')
    (dis : Disjoint (VDivR.supp e) (VDivR.supp e')) :
    (m).Q.desk.apart a.v b.v := by
  change Disjoint (VDivR.supp a.price) (VDivR.supp b.price)
  unfold Loaded at *
  rw [ha,hb]
  apply Set.disjoint_left.mpr
  intro q h₁ h₂
  obtain ⟨q,rfl⟩ := (σ.day i).sees (g.eff he) h₁
  change q ∈ (σ.X i).farm.supp _ at h₁ h₂
  rw [g.supp he] at h₁
  rw [g.supp he'] at h₂
  exact Set.disjoint_left.mp dis h₁ h₂

end Loaded

variable {b : Bool} {C : Crate t J} {v : σ.Deck b C.Y i}
variable (hv : (σ.mount f d i).IsRamp (σ.ramp f d C v))

abbrev rampDesk (hv : (m).IsRamp (σ.ramp f d C v)) :=
  hv.good.deskHom hv.mount.healthy

lemma Loaded.deposited (p : (σ.readmit b C.Y).Arrow Z) (a : C.Q.Coffer n)
    {c : (m).Q.Coffer n} {e} (hc : Loaded u e c)
    (eq : p.transplant.fee a.price = e) :
    (rampDesk hv).depth a.v = c.v ∧ (rampDesk hv).depth a.w = c.w := by
  refine Counter.Coffer.transferred hv.good hv.mount.healthy v.scalar ?_
  change v.transplant.fee a.price = _
  rw [σ.solid.dock_uniq v (u.pre p),u.transplant_pre]
  exact ((congrArg u.transplant.fee eq).trans (Eq.symm hc))

lemma rampDesk_hor {x y} (eq : f.cover J x = f.cover G y) :
    (m).Q.desk.ZeroOn [(m).Q.desk.top]
      ((rampDesk hv).poly (C.Q.desk.deriv (C.Q.hor x)) -
        (m).Q.desk.deriv ((m).Q.hor ((m).inlet G y))) := by
  refine hv.good.zeroOn_hor hv.mount.healthy ?_
  change (m).Q.L (rx ((m).inlet J) x) = _
  rw [Mount.rx_inlet,Airspace.mount_inlet,Airspace.mount_inlet,eq]

end OAI.NumberTheory.Langlands.LatticeModifications.Summit
