module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Divisor

/-!
# Action on cycles
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

universe u v w

open SFT

variable {k E : Type} [Field k] [Field E]
variable {X Y Z : SchFT k} {d : ℕ}
variable {H : Coh.{u} k E} {c : H.C1} {t : H.Trace}

open RationalCycle Order

/-- Codimension cannot decrease along flat pullback. -/
lemma coheight_flat {X Y : Scheme} (f : X ⟶ Y) [Flat f] (x : X) :
    coheight (f x) ≤ coheight x := by
  refine coheight_le_iff'.mpr fun chain eq => ?_
  induction chain using RelSeries.inductionOn generalizing x with
  | singleton => simp
  | cons p y step ih =>
    simp only [RelSeries.head_cons] at eq
    subst y
    change f x < p.head at step
    obtain ⟨z,le,e⟩ := Flat.generalizingMap f step.le
    have lt : x < z := lt_of_le_not_ge le fun ge => step.not_ge (by
      rw [← e]; exact Specializes.map ge f.continuous)
    simpa using (add_le_add_left (ih z e.symm) 1).trans (coheight_add_one_le lt)

/-- Flat pull respects codimension bounds. -/
lemma codimGE_comap {k' : Type} [Field k'] {X : SchFT k'} (f : X.X ⟶ Y.X) [Flat f] {r} {I : Y.X.IdealSheafData}
    (h : Y.CodimGE r I.support) : X.CodimGE r (I.comap f).support := by
  rw [I.support_comap]
  exact fun x hx => (h _ hx).trans (coheight_flat f x)

lemma codimGE_point (x : X.X) : X.CodimGE (cod X x) (pointIdeal x).support := by
  rw [support_pointIdeal]
  intro y hy
  have le : y ≤ x := specializes_iff_mem_closure.mpr hy
  rw [← coheight_eq]; exact coheight_anti le

variable [CharZero E]

lemma Weak.pull_cycle [CycleIntersection] [ChernIdentities.{u}] (w : H.Weak c)
    (hx : SP X) (hy : SP Y) (f : X ⟶ Y) (flat : Flat f.hom) (z : RationalCycle Y) :
    H.qcl c X (RationalCycle.pull f z) = H.pullTotal f (H.qcl c Y z) := by
  induction z using RationalCycle.induction with
  | zero => simp
  | add _ _ hi hj => simp only [map_add, hi, hj]
  | smul _ _ hi => rw [map_smul, qcl_smul, qcl_smul, hi, map_smul]
  | prime y =>
    rw [pull_prime, RationalCycle.fundamental, qcl_ofCycles, ← incl_cycle,
      w.fundamental hx _ _ (codimGE_comap _ (codimGE_point (X := Y) y)),
      qcl_prime, H.prime_eq_ch c Y y (coheight_eq Y y), pullTotal_incl,
      w.splitting.power.pull_ch hx hy, K0.prime,
      hy.prime.pull_flat hx.prime.regular f.hom flat]

namespace Core

variable (r : H.Core c t)
include r

lemma push_cycle (hx : SP X) (hy : SP Y) (f : X ⟶ Y) (z : RationalCycle X) :
    H.qcl c Y (RationalCycle.push f z) = H.push t f (H.qcl c X z) := by
  induction z using RationalCycle.induction with
  | zero => simp
  | add _ _ hi hj => simp only [map_add, hi, hj]
  | smul _ _ hi => rw [map_smul, qcl_smul, qcl_smul, hi, map_smul]
  | prime x => rw [RationalCycle.push_prime, map_nsmul, qcl_prime, qcl_prime, r.push_prime hx hy]

lemma trace_cycle (hx : SP X) (z : RationalCycle X) : t X (H.qcl c X z) = RationalCycle.degree X z := by
  classical
  induction z using RationalCycle.induction with
  | zero => simp
  | add _ _ hi hj => simp only [map_add, hi, hj, Rat.cast_add]
  | smul _ _ hi => rw [qcl_smul, map_smul, hi, map_smul,
      smul_eq_mul, smul_eq_mul, Rat.cast_mul]
  | prime x =>
    rw [qcl_prime, degree_prime]
    split
    · rename_i h; rw [r.trace_prime hx x h, Rat.cast_one]
    · rename_i h
      rw [← r.trace_push r.toLaw hx (sp_base k) X.toBase, r.push_prime hx (sp_base k)]
      have e : X.π.residueDegree x = 0 :=
        X.π.residueDegree_zero_of_height_lt (𝟙 _) (by
          rw [height_zero.mpr (show ClosedPt (X.π x) from isClosed_singleton)]
          exact pos_iff_ne_zero.mpr (fun eq => h (height_zero.mp eq)))
      rw [show X.toBase.hom.residueDegree x = 0 from e, zero_smul, map_zero, Rat.cast_zero]

lemma alg_push (hx : SP X) (hy : SP Y) (f : X ⟶ Y) {x}
    (h : x ∈ H.alg (H.cycle c) X) : H.push t f x ∈ H.alg (H.cycle c) Y := by
  obtain ⟨z,rfl⟩ := (H.alg_iff_qcl c _).mp h
  rw [← r.push_cycle hx hy]
  exact H.qcl_alg c _

lemma trace_alg (hx : SP X) {x} (h : x ∈ H.alg (H.cycle c) X) :
    ∃ q : ℚ, t X x = (q : E) := by
  obtain ⟨z,rfl⟩ := (H.alg_iff_qcl c _).mp h
  exact ⟨_,r.trace_cycle hx z⟩

end Core

def Acts (c : H.C1) (u : Op X) (x : H.Total X) : Prop :=
  ∀ z, H.qcl c X (u z) = x * H.qcl c X z

namespace Acts

variable {u v : Op X} {x y : H.Total X}

lemma one : Acts c (1 : Op X) 1 := fun _ => (one_mul _).symm

lemma zero : Acts c (0 : Op X) 0 := fun z => by simp

lemma add (h : Acts c u x) (g : Acts c v y) : Acts c (u+v) (x+y) :=
  fun z => by rw [LinearMap.add_apply, map_add, h, g, add_mul]

lemma neg (h : Acts c u x) : Acts c (-u) (-x) :=
  fun z => by rw [LinearMap.neg_apply, map_neg, h, neg_mul]

lemma mul (h : Acts c u x) (g : Acts c v y) : Acts c (u*v) (x*y) :=
  fun z => by rw [Module.End.mul_apply, h, g, mul_assoc]

lemma smul (h : Acts c u x) (q : ℚ) : Acts c (q • u) ((q:E) • x) :=
  fun z => by rw [LinearMap.smul_apply, qcl_smul, h, smul_mul_assoc]

lemma pow (h : Acts c u x) (n : ℕ) : Acts c (u^n) (x^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [_root_.pow_succ, _root_.pow_succ]; exact ih.mul h

lemma unit [ChernIdentities.{u}] [CycleIntersection] (h : Acts c u x) (w : H.Weak c) (hx : SP X) :
    H.qcl c X (u (RationalCycle.unit X)) = x := by
  rw [h, w.unit hx, mul_one]

end Acts

/-- CycleClass arising from tests. -/
def polys (c : H.C1) (τ : Tests X) : Subring (H.Total X) where
  carrier := {x | ∃ u ∈ testers τ, Acts c u x}
  zero_mem' := ⟨0, zero_mem _, Acts.zero⟩
  add_mem' := by
    rintro _ _ ⟨_, hu,h⟩ ⟨_, hv,g⟩; exact ⟨_, add_mem hu hv, h.add g⟩
  neg_mem' := by
    rintro _ ⟨_, hu,h⟩; exact ⟨_, neg_mem hu, h.neg⟩
  one_mem' := ⟨1, one_mem _, Acts.one⟩
  mul_mem' := by
    rintro _ _ ⟨_, hu,h⟩ ⟨_, hv,g⟩; exact ⟨_, mul_mem hu hv, h.mul g⟩

lemma polys_rat {τ : Tests X} (q : ℚ) {x} (h : x ∈ polys c τ) :
    (q:E) • x ∈ polys c τ := by
  obtain ⟨_,hu,act⟩ := h
  exact ⟨_, (testers τ).smul_mem hu q, act.smul q⟩

lemma pb_sp (hx : SP X) {V : SheafM X.X} {n} {f : Y ⟶ X} {L}
    (p : SmoothProjectiveBundle V n f.hom L) : SP Y := by
  have := p.smooth
  have := p.proj
  have := hx.1
  have := hx.2
  unfold SP; rw [← f.over]; exact ⟨inferInstance,inferInstance⟩

lemma tests [ProjectiveBundles] (hx : SP X) : Nonempty (Tests X) := by
  have (V : SheafM X.X) (n : ℕ) (h : V.VBOfRank (n+1)) :
      Nonempty (Data V n) := by
    obtain ⟨P,f,L,p⟩ := ProjectiveBundles.exists_pb X hx.sqp.2 V h
    obtain ⟨u,hu⟩ := cuts (pb_sp hx p) L
    exact ⟨P,f,L,p,u,hu⟩
  exact ⟨fun V n h => (this V n h).some⟩

variable [CycleIntersection] [ChernIdentities.{u}]

namespace Core

variable (r : H.Core c t)
include r

lemma acts_segre (hx : SP X) {V : SheafM X.X} {n} (D : Data V n) (i : ℕ) :
    Acts c (segre D i)
      (H.push t D.π (H.cTotal c D.space D.L ^ (n+i))) := by
  have hp := pb_sp hx D.pb
  have := D.pb.smooth
  have cut : Acts c D.cut (H.cTotal c D.space D.L) := r.cut hp D.isCut
  intro z
  rw [segre, LinearMap.comp_apply, LinearMap.comp_apply, r.push_cycle hp hx,
    cut.pow, r.pull_cycle hp hx D.π inferInstance, r.push_pull r.toLaw hp hx]

lemma segre_mem (hx : SP X) (τ : Tests X) (V : SheafM X.X) (n : ℕ)
    (h : V.VBOfRank (n+1)) (i : ℕ) :
    let D := τ V n h
    H.push t D.π (H.cTotal c D.space D.L ^ (n+(i+1))) ∈ polys c τ :=
  ⟨_, Algebra.subset_adjoin ⟨V,n,h,i,rfl⟩, r.acts_segre hx _ _⟩

lemma test (hx : SP X) {τ : Tests X} {u} (h : u ∈ testers τ) :
    Acts c u (H.qcl c X (u (RationalCycle.unit X))) := by
  suffices ∃ x, Acts c u x by
    obtain ⟨_,act⟩ := this
    rwa [act.unit r.toWeak hx]
  induction h using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨_,_,_,_,rfl⟩ := hu
    exact ⟨_, r.acts_segre hx _ _⟩
  | algebraMap q =>
    rw [Algebra.algebraMap_eq_smul_one]; exact ⟨_, Acts.one.smul q⟩
  | add _ _ _ _ h g => exact ⟨_, h.choose_spec.add g.choose_spec⟩
  | mul _ _ _ _ h g => exact ⟨_, h.choose_spec.mul g.choose_spec⟩

end Core

lemma Weak.alg_of_polys (w : H.Weak c) (hx : SP X) {τ : Tests X} {x}
    (h : x ∈ polys c τ) : x ∈ H.alg (H.cycle c) X := by
  obtain ⟨_,_,act⟩ := h
  rw [← act.unit w hx]
  exact H.qcl_alg c _

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh
