module

public import OAI.NumberTheory.Langlands.LatticeModifications.TrajResidue
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Detect
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-!
# Window, degree, and compact ranges

A window without real offset is determined by the degree and new label,
using freeness of the degree-zero stabilizer. On compact ranges this extends
to small offsets. Also, windows in compact ranges preserve uniform bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open ArithmeticGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt _root_.Topology Filter Set MGL

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

variable {l : S.Scope p} {q : l.Quake}

section
variable [HaveLocale]

@[simp] lemma view_one (d) : l.view d 1 = d := by
  let := l.action
  exact l.geometry_OK.view_one _

lemma view_mul (d) (a b) : l.view d (a*b) = l.view (l.view d a) b := by
  let := l.action
  exact (l.geometry_OK.act ..).symm

namespace Quake.Site

@[simp] lemma window_one {s} (x : q.Site s) : x.window 1 = x :=
  Site.ext (by simp [window]) (view_one _)

lemma window_mul {s} (x : q.Site s) (a b) :
    x.window (a*b) = (x.window a).window b :=
  Site.ext (by simp [window,shift_mul]) (view_mul ..)

end Quake.Site
end

lemma vertexDeg_mul (x y : S.Rows (FrameC p)) :
    vertexDeg (x*y) = vertexDeg x + vertexDeg y := by
  let := Fintype.ofFinite S.Emb
  simp [vertexDeg_eq, Coset.redDegree_mk, finsum_eq_sum_of_fintype, Residual.degree_mul,
    Finset.sum_add_distrib]

lemma degree_smul (x : S.Rows (FrameC p)) (y : Coset S.n S.Emb (AinfC p) (FrameC p)) :
    (x • y).redDegree = vertexDeg x + y.redDegree := by
  cases y
  rename_i y
  have h := vertexDeg_mul x y
  rw [vertexDeg_eq (x*y),vertexDeg_eq y] at h
  exact h

variable (l)

def jump (j : l.J) : ℤ := vertexDeg (S := S) (l.field.gauge j)

lemma jump_mul (i j) : l.jump (i*j) = l.jump i + l.jump j := by
  rw [jump,map_mul,vertexDeg_mul]; rfl

@[simp] lemma jump_one : l.jump 1 = 0 := by simpa using l.jump_mul 1 1

@[simp] lemma jump_inv (i) : l.jump i⁻¹ = -l.jump i := by
  have := l.jump_mul i i⁻¹
  rw [mul_inv_cancel, jump_one] at this
  omega

variable {l}

namespace Quake

lemma redDegree_shift {s} (x : q.String s) (j) :
    (q.shift j x).redDegree = l.jump j + x.redDegree :=
  degree_smul _ _

namespace Site

variable {s : Bool}

lemma degree_window (x : q.Site s) (w) :
    (x.window w).plate.degree = x.plate.degree - l.jump w.2.1 := by
  rw [plate_degree,plate_degree,window]
  simp [redDegree_shift, sub_eq_add_neg, add_comm]

lemma window_degree (x : q.Site s) (w : l.Window) (hj : w.2.1 = 1) :
    (x.window w).plate.degree = x.plate.degree := by
  rw [degree_window,hj,jump_one,sub_zero]

lemma Common.window {x y : q.Site s} (h : x.Common y) (w) :
    (x.window w).Common (y.window w) :=
  ⟨congrArg (l.view · w) h.1, by rw [degree_window,degree_window,h.2]⟩

end Site
end Quake

variable (l)

private lemma gauge_bounded (j : l.J) {b} (hj : (J.gauge j).Bounded b) :
    (Gauge.map (Frame.red p _) (l.field.gauge j)).Bounded b := by
  let y := Gauge.map (Laurent.map <| CpUnram.resLift p) (J.gauge j)
  have h : y.Bounded b := hj.map _
  have he : Gauge.map (Frame.red p _) (l.field.gauge j) =
      Gauge.map (Laurent.map (unitBall.residue _)) y := by
    ext i k h
    exact Frame.red_of (y i|>.val k h)
  rw [he]
  exact h.map _

lemma jump_unit {j : l.J} (hj : j ∈ J.unit _ _ _ _) :
    l.jump j = 0 := by
  obtain ⟨y,hy⟩ := Gauge.bounded_zero_iff.mp <| gauge_bounded l j (J.mem_unit.mp hj)
  rw [jump,vertexDeg_eq,Coset.redDegree_mk]
  change ∑ᶠ e, Residual.degree ((Gauge.map (Frame.red p _) (l.field.gauge j)) e) = 0
  rw [← hy]
  change ∑ᶠ e, Residual.degree (Matrix.GeneralLinearGroup.map Laurent.of (y e)) = 0
  simp [Residual.degree_of]

lemma shift_bounded {q : l.Quake} {s} {j : l.J} {b} (hj : (J.gauge j).Bounded b)
    {x : q.String s} {a} (hx : x.Bounded a) :
    (q.shift j x).Bounded (a+b) := by
  rw [Tags.String.Bounded,Quake.shift_lat]
  unfold Tags.String.Bounded at hx
  generalize x.lat (Fin.last _) = t at *
  cases t
  rename_i y
  change (Gauge.map (Frame.red p _) (l.field.gauge j * y)).Bounded (a+b)
  rw [map_mul,add_comm]
  exact (gauge_bounded l j hj).mul hx

variable [HaveLocale]

private lemma unit_nhds (j : l.J) : (j⁻¹ * ·) ⁻¹' ((J.unit _ _ _ _ : Subgroup l.J) : Set l.J) ∈ 𝓝 j := by
  refine (J.Valid.co.isOpen.preimage ?_).mem_nhds ?_
  · exact continuous_const.mul continuous_id
  · simp

lemma jump_continuous : Continuous l.jump := by
  rw [continuous_iff_continuousAt]
  intro j
  suffices h : (fun _ => l.jump j) =ᶠ[𝓝 j] l.jump from continuousAt_const.congr h
  have hm := unit_nhds l j
  filter_upwards [hm] with i hi
  have h := l.jump_unit (j := j⁻¹*i) hi
  rw [jump_mul,jump_inv] at h
  omega

lemma bounded_compact {U : Set l.J} (hU : IsCompact U) :
    ∃ b : ℕ, ∀ j ∈ U, (J.gauge j).Bounded b := by
  choose n hn using fun j : l.J => (J.gauge j).exists_bounded
  obtain ⟨t,_,ht⟩ := hU.elim_nhds_subcover _ (fun j _ => unit_nhds l j)
  let s := t.sup fun j => (n j).toNat
  refine ⟨s,fun i hi => ?_⟩
  obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp (ht hi)
  have hc : (J.gauge (j⁻¹*i)).Bounded 0 := J.mem_unit.mp h
  have hci := (hn j).mul hc
  rw [← map_mul,mul_inv_cancel_left,add_zero] at hci
  have : (n j).toNat ≤ s := Finset.le_sup (f := fun j => (n j).toNat) hj
  exact hci.weaken (by omega)

lemma thick_window {U : Set l.J} (hU : IsCompact U) :
    ∃ k : ℕ, ∀ {q : l.Quake} {s} (x : q.Site s) (w : l.Window),
      w.2.1 ∈ U → ∀ {n}, x.plate.Thick n → (x.window w).plate.Thick (n + k) := by
  obtain ⟨k,hk⟩ := l.bounded_compact hU
  refine ⟨k,?_⟩
  intro q s x w hw n
  rw [x.plate_thick,Quake.Site.plate_thick,Nat.cast_add]
  exact l.shift_bounded (by rw [map_inv]; exact (hk _ hw).inv)

variable [HaveBridge]

lemma jump_free (d) (j : l.J) (h : l.jump j = 0) (v) (e : l.view d (1,j,v) = d) :
    j = 1 ∧ v = 1 := by
  let := l.action
  have hy : logDet (insertPrime (l.localize j)) = 1 := by
    apply Multiplicative.toAdd.injective
    rw [l.bridge.logDet_gauge j]
    unfold jump at h
    simp [h]
  obtain rfl := l.free_det d j hy v e
  exact ⟨rfl,(l.geometry_OK.free_offset _ _ _ e).2⟩

lemma uniform_jump {U : Set l.J} (hU : IsCompact U)
    {D : Set (AutoSpace S.n F)} (hD : IsCompact D) :
    ∃ V ∈ 𝓝 (1 : Offset S.n F), ∀ d ∈ D, ∀ (w w' : l.Window),
      (w.1 ∈ V ∧ w.2.1 ∈ U) → (w'.1 ∈ V ∧ w'.2.1 ∈ U) →
      l.jump w.2.1 = l.jump w'.2.1 → l.view d w = l.view d w' → w = w' := by
  let := l.action
  let := l.geometry_OK.compact
  let T := U ×ˢ (univ : Set l.geometry.V)
  have hT : IsCompact T := hU.prod isCompact_univ
  let C := (T ×ˢ T) ∩ {z | l.jump z.1.1 = l.jump z.2.1}
  have hC : IsCompact C := (hT.prod hT).inter_right (isClosed_eq
    (l.jump_continuous.comp continuous_fst.fst) (l.jump_continuous.comp continuous_snd.fst))
  let f : (AutoSpace S.n F × (l.J × l.geometry.V) × (l.J × l.geometry.V)) ×
      Offset S.n F × Offset S.n F → AutoSpace S.n F × l.Window × l.Window :=
    fun z => (z.1.1,(z.2.1,z.1.2.1),z.2.2,z.1.2.2)
  obtain ⟨V,hV,h⟩ := Plaque.Geo.widen (y := 1) (hD.prod hC)
    (l.geometry_OK.open_reads.preimage (show Continuous f by unfold f; fun_prop)) (by
      rintro ⟨d,⟨j,v⟩,k,u⟩ ⟨_,_,h⟩ e
      change l.jump j = l.jump k at h
      change l.view d (1,j,v) = l.view d (1,k,u) at e
      have e' : l.view d ((1,j,v) * (1,k,u)⁻¹) = d := by
        rw [view_mul,e,←view_mul,mul_inv_cancel,view_one]
      simp only [Prod.mk_mul_mk,Prod.inv_mk,inv_one,one_mul] at e'
      obtain ⟨h₁,h₂⟩ := l.jump_free d (j*k⁻¹) (by simp [jump_mul,h]) _ e'
      obtain rfl := mul_inv_eq_one.mp h₁
      obtain rfl := mul_inv_eq_one.mp h₂
      rfl)
  exact ⟨V,hV,fun d hd w u hw hu e => h (d,w.2,u.2)
    ⟨hd,⟨⟨hw.2,trivial⟩,hu.2,trivial⟩,e⟩ _ hw.1 _ hu.1⟩

lemma unique_window {U : Set l.J} (hU : IsCompact U)
    {D : Set (AutoSpace S.n F)} (hD : IsCompact D) :
    ∃ V ∈ 𝓝 (1 : Offset S.n F), ∀ {q : l.Quake} {s} {x : q.Site s}, x.label ∈ D →
      Set.InjOn (fun w => ((x.window w).label, (x.window w).plate.degree))
        {w | w.1 ∈ V ∧ w.2.1 ∈ U} := by
  obtain ⟨V,hV,h⟩ := l.uniform_jump hU hD
  refine ⟨V,hV,?_⟩
  intro q s x hx u hu w hw eq
  obtain ⟨e,d⟩ := Prod.mk.inj eq
  rw [Quake.Site.degree_window,Quake.Site.degree_window] at d
  exact h _ hx _ _ hu hw (by omega) e

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
