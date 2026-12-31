module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Cone
public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Hom
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Comparing counters

A map transports horizontal widths and vertical fees. `Map.Good` says
the map respects positivity, supports, and local line relations.
A good map induces a hom of desks, so scripts can be read at the richer
stage.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter

open AG Lab _root_.CategoryTheory

variable {R R' R'' : Roster} {S : Shape R} {T : Shape R'} {U : Shape R''}
variable {σ τ ρ : Type} {P : Counter S σ} {Q : Counter T τ} {W : Counter U ρ}

/-- Local line relation (meaning of desk triviality) on support of d. -/
def Triv (P : Counter S σ) (d : VDivR P.M.param) (x : EPicR P.M.special.gd) : Prop :=
  ∀ ⦃Z : Space R.k⦄ ⦃I : GD Z⦄ ⦃g : Z ⟶ P.M.special.space⦄ (a : GD.Map I P.M.special.gd g),
    Reduced Z → (∀ p, Space.ptMap (g ≫ P.M.spIncl) p ∈ VDivR.supp d) →
      EPicR.pull a x = 0

lemma desk_trivial [Finite σ] {d : P.E} {z} :
    P.desk.trivialOn d z ↔ P.Triv (P.costs.eCost d) (P.H z) := Iff.rfl

@[ext] structure Map (P : Counter S σ) (Q : Counter T τ) where
  base : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)
  fee : VDivR P.M.param →ₗ[ℝ] VDivR Q.M.param

namespace Map

@[simps] def id (P : Counter S σ) : Map P P := ⟨.id,.id⟩

@[simps] def comp (g : Map Q W) (f : Map P Q) : Map P W :=
  ⟨g.base.comp f.base,g.fee.comp f.fee⟩

variable [Finite σ]

abbrev wd (f : Map P Q) := rx f.base

structure Good (f : Map P Q) : Prop where
  nonneg {w} : 0 ≤ w → 0 ≤ f.wd w
  rational {d} : RealCoeff.Rational d → RealCoeff.Rational (f.fee d)
  eff {d} : VDivR.Eff d → VDivR.Eff (f.fee d)
  scalar : ∃ c : ℚ, 0 < c ∧ f.fee (VDivR.scalar _) = c • VDivR.scalar _
  apart {d e} : VDivR.Eff d → VDivR.Eff e → Disjoint (VDivR.supp d) (VDivR.supp e) →
    Disjoint (VDivR.supp (f.fee d)) (VDivR.supp (f.fee e))
  triv {d w x} : VDivR.Eff d → P.Triv d (P.L w - P.M.cl x) →
    Q.Triv (f.fee d) (Q.L (f.wd w) - Q.M.cl (f.fee x))
  weak {w d} : P.L w - P.M.cl d ∈ P.M.special.gd.weak →
    Q.L (f.wd w) - Q.M.cl (f.fee d) ∈ Q.M.special.gd.weak

def Lit (f : Map P Q) := ∀ ⦃w⦄, 0 ≤ w → w ≠ 0 → f.wd w ≠ 0

def vec (f : Map P Q) : (P.ι → ℝ) →ₗ[ℝ] (Q.ι → ℝ) :=
  Q.paint.comp ((f.wd.comp P.width).prod (f.fee.comp P.fee))


variable (f : Map P Q)

@[simp] lemma width_vec (x) : Q.width (f.vec x) = f.wd (P.width x) := rfl

lemma fee_vec (q : Q.Healthy) (x) : Q.fee (f.vec x) = f.fee (P.fee x) :=
  Q.fee_paint q.full _

lemma vec_hor (w) : f.vec (P.hor w) = Q.hor (f.wd w) := by
  change Q.costs.pair (f.wd w,Q.costs.coord (f.fee (P.fee (P.hor w)))) = _
  rw [fee_hor,map_zero,map_zero]; rfl

lemma H_vec (q : Q.Healthy) (x) :
    Q.H (f.vec x) = Q.L (f.wd (P.width x)) - Q.M.cl (f.fee (P.fee x)) := by
  rw [H_apply,width_vec,fee_vec f q]

@[simp] lemma wd_id (w) : (id P).wd w = w :=
  congrArg (fun r => r.vec w) (Route.ofRat_id (ι := σ))

@[simp] lemma wd_comp [Finite τ] (g : Map Q W) (w) :
    (g.comp f).wd w = g.wd (f.wd w) :=
  congrArg (fun r => r.vec w) (Route.ofRat_comp g.base f.base)

lemma vec_id (p : P.Healthy) : (id P).vec = LinearMap.id := by
  refine LinearMap.ext fun x => P.label_ext p.full (wd_id _) ?_
  exact fee_vec _ p x

lemma vec_comp [Finite τ] (g : Map Q W) (q : Q.Healthy) :
    (g.comp f).vec = g.vec.comp f.vec := by
  refine LinearMap.ext fun x => ?_
  change W.paint (_,_) = W.paint (_,_)
  simp only [LinearMap.comp_apply, width_vec,fee_vec f q,wd_comp]
  rfl


lemma good_id : (id P).Good where
  nonneg h := by rw [wd_id]; exact h
  rational h := h
  eff h := h
  scalar := ⟨1,zero_lt_one,(one_smul ..).symm⟩
  apart _ _ h := h
  triv _ h := by rw [wd_id]; exact h
  weak h := by rw [wd_id]; exact h

variable {f}

lemma Good.comp [Finite τ] {g : Map Q W} (b : g.Good) (a : f.Good) : (g.comp f).Good where
  nonneg h := by rw [wd_comp]; exact b.nonneg (a.nonneg h)
  rational h := b.rational (a.rational h)
  eff h := b.eff (a.eff h)
  scalar := by
    obtain ⟨c,hc,cx⟩ := a.scalar
    obtain ⟨d,hd,dx⟩ := b.scalar
    exact ⟨c*d,mul_pos hc hd,by simp [cx,dx,mul_smul]⟩
  apart h i e := b.apart (a.eff h) (a.eff i) (a.apart h i e)
  triv h e := by rw [wd_comp]; exact b.triv (a.eff h) (a.triv h e)
  weak h := by rw [wd_comp]; exact b.weak (a.weak h)


def route (f : Map P Q) := Route.ofReal f.vec

open Classical in
def mat (f : Map P Q) : (P.ι → ℚ) →ₗ[ℚ] (Q.ι → ℚ) :=
  if h : ∃ m : (P.ι → ℚ) →ₗ[ℚ] (Q.ι → ℚ), ∀ x, f.vec (qr x) = qr (m x)
    then h.choose else 0

private lemma qr_inj {α : Type} : Function.Injective (qr (ι := α)) :=
  fun _ _ e => funext fun i => Rat.cast_injective (α := ℝ) (congrFun e i)

namespace Good

variable (a : f.Good) (q : Q.Healthy)
include a

lemma effective {d} (h : VDivR.Effective d) : VDivR.Effective (f.fee d) := by
  induction h with
  | eff h => exact .eff (a.eff h)
  | add _ _ i j => rw [map_add]; exact i.add j
  | smul _ h i => rw [map_smul]; exact i.smul h

include q

lemma qr_mat (x) : f.vec (qr x) = qr (f.mat x) := by
  suffices h : ∃ m : (P.ι → ℚ) →ₗ[ℚ] (Q.ι → ℚ), ∀ y, f.vec (qr y) = qr (m y) by
    rw [mat,dite_eq_left h]; exact h.choose_spec x
  have h x : ∃ y, f.vec (qr x) = qr y := by
    obtain ⟨y,w,e⟩ := Q.label_rat q.full (f.base (P.width x)) (a.rational (P.fee_rat x))
    exact ⟨y,Q.label_ext q.full (by simp [wd,w]) (by rw [fee_vec f q,e])⟩
  choose m hm using h
  exact ⟨{toFun := m
          map_add' := fun x y => qr_inj (by simp [← hm])
          map_smul' := fun c x => qr_inj (by simp [← hm])},hm⟩


lemma route_eq : f.route = Route.ofRat f.mat :=
  Route.ext_qr (by simp [route]) fun x => by simp [route,a.qr_mat q]

lemma width_mat (x) : Q.width (f.mat x) = f.base (P.width x) :=
  qr_inj (by rw [← width_qr,← a.qr_mat q,width_vec,width_qr]; exact rx_qr ..)

lemma mat_hor (w) : f.mat (P.hor w) = Q.hor (f.base w) :=
  qr_inj (by rw [← a.qr_mat q,← hor_qr,vec_hor]; simp [wd])

lemma silver {x} (hx : P.Silver x) : Q.Silver (f.vec x) := by
  rw [Silver,width_vec,fee_vec f q,H_vec f q]
  exact ⟨a.nonneg hx.1,a.effective hx.2.1,a.weak hx.2.2⟩

lemma live (l : f.Lit) {x} (hx : P.Live x) : Q.Live (f.vec x) :=
  ⟨a.silver q hx.1,l hx.1.1 hx.2⟩

variable [Finite τ]

lemma safe (p : P.Healthy) : f.route.Safe P.cone Q.cone where
  zero := by simpa [route] using Q.cone.zero_mem_ctube
  nn hx := q.nn.mpr (a.silver q (p.nn.mp hx))

omit q in
lemma safe_base : (Route.ofRat f.base).Safe (orthant σ) (orthant τ) where
  zero := by simpa using (orthant τ).zero_mem_ctube
  nn hx := orthant_nn.mpr (a.nonneg (orthant_nn.mp hx))

end Good


open Collapse

namespace Good

variable (a : f.Good) (q : Q.Healthy)
include a q

lemma exists_depth : ∃ r : P.E →+ Q.E, ∀ d,
    Q.costs.eCost (r d) = f.fee (P.costs.eCost d) := by
  choose r hr using fun d => q.full.range_eCost (a.eff (P.costs.eff d))
  exact ⟨{toFun := r
          map_zero' := q.full.eCost_inj (by simp [hr])
          map_add' := fun _ _ => q.full.eCost_inj (by simp [hr])}, hr⟩

def depth : P.E →+ Q.E := (a.exists_depth q).choose

lemma eCost_depth (d : P.E) : Q.costs.eCost (a.depth q d) = f.fee (P.costs.eCost d) :=
  (a.exists_depth q).choose_spec d

lemma depth_top : Dom Q.costs.scalar (a.depth q P.costs.scalar) := by
  obtain ⟨c,hc,e⟩ := a.scalar
  obtain ⟨n,hn⟩ := exists_nat_ge c⁻¹
  obtain ⟨d,hd⟩ := q.full.range_eCost ((VDivR.eff_scalar _).smul
    (sub_nonneg.mpr ((inv_le_iff_one_le_mul₀ hc).mp hn)))
  refine ⟨n,d,q.full.eCost_inj ?_⟩
  rw [map_nsmul,map_add,a.eCost_depth,Costs.eCost_scalar,Costs.eCost_scalar,e,hd,
    sub_smul,one_smul,mul_smul,Nat.cast_smul_eq_nsmul]
  abel


variable [Finite τ]

def deskHom : Desk.Hom P.desk Q.desk where
  route := f.route
  depth := a.depth q
  top := a.depth_top q
  v d := by
    change _ = f.vec (P.desk.v d)
    exact Q.label_ext q.full
      (by rw [width_v,width_vec,width_v,map_zero])
      (by rw [fee_v,fee_vec f q,fee_v,map_neg,a.eCost_depth])
  apart {d e} g := by
    change Disjoint (VDivR.supp (Q.costs.eCost _)) (VDivR.supp (Q.costs.eCost _))
    rw [a.eCost_depth,a.eCost_depth]
    exact a.apart (P.costs.eff d) (P.costs.eff e) g
  triv {d x} i := by
    rw [desk_trivial,a.eCost_depth]
    change Q.Triv _ (Q.H (f.vec x))
    rw [H_vec f q]
    exact a.triv (P.costs.eff d) i

lemma mat_relax (d : P.E) : f.mat (P.relax d) = Q.relax (a.depth q d) := by
  apply qr_inj
  rw [← a.qr_mat q]
  exact ((a.deskHom q).v d).symm

end Good

lemma square [Finite τ] (f : Map P Q) :
    f.route.comp P.dir.old = Q.dir.old.comp (Route.ofRat f.base) := by
  apply Route.ext_vec
  · simp [dir,route]
  intro w
  simp [dir_old_vec,route,vec_hor,wd]


lemma route_id (p : P.Healthy) : (id P).route = Route.id _ := by
  rw [route,vec_id p,Route.ofReal_id]

lemma deskHom_id (p : P.Healthy) :
    (good_id (P := P)).deskHom p = Desk.Hom.id P.desk := by
  refine Desk.Hom.ext (route_id p) (AddMonoidHom.ext fun d => ?_)
  exact p.full.eCost_inj (good_id.eCost_depth p d)

lemma route_comp [Finite τ] (g : Map Q W) (q : Q.Healthy) :
    (g.comp f).route = g.route.comp f.route := by
  rw [route,vec_comp f g q, Route.ofReal_comp]
  rfl

lemma Good.deskHom_comp [Finite τ] [Finite ρ] {g : Map Q W}
    (b : g.Good) (a : f.Good) (q : Q.Healthy) (w : W.Healthy) :
    (b.comp a).deskHom w = (b.deskHom w).comp (a.deskHom q) := by
  refine Desk.Hom.ext (route_comp g q) (AddMonoidHom.ext fun d => w.full.eCost_inj ?_)
  change W.costs.eCost ((b.comp a).depth w d) = W.costs.eCost (b.depth w (a.depth q d))
  rw [eCost_depth,eCost_depth,eCost_depth]; rfl

lemma lit_id : (id P).Lit := fun _ _ e => by rw [wd_id]; exact e

lemma Lit.comp [Finite τ] {g : Map Q W} (b : g.Lit) (a : f.Lit) (h : f.Good) :
    (g.comp f).Lit := fun _ i j => by rw [wd_comp]; exact b (h.nonneg i) (a i j)

end Map
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter

