module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Marked
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QuasiMatrices
public import OAI.NumberTheory.Transcendence.MixedTate.AV.RAPI

/-! # Periods and quasi-periods realized -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Module UpperHalfPlane Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

local notation "Pair" => _root_.PeriodPair

namespace Width

variable (P : Pair)

def orient (x : ℂ) : ℂ := if 0 < (P.ω₂ / P.ω₁).im then x else -x

lemma w_ne : P.ω₁ ≠ 0 := P.indep.ne_zero 0

lemma width : ∃ τ : ℍ, P.ω₂ = orient P (τ * P.ω₁) := by
  let z := P.ω₂ / P.ω₁
  have e : z * P.ω₁ = P.ω₂ := div_mul_cancel₀ _ (w_ne P)
  have ne : z.im ≠ 0 := by
    intro h
    have hz : (z.re : ℂ) = z := by apply Complex.ext <;> simp [h]
    have := LinearIndependent.pair_iff.mp P.indep z.re (-1) (by simp [Complex.real_smul,hz,e])
    simp at this
  by_cases h : 0 < z.im
  · exact ⟨⟨z,h⟩,by rw [orient,ite_eq_left h]; exact e.symm⟩
  · exact ⟨⟨-z,by simpa using lt_of_le_of_ne (not_lt.mp h) ne⟩,by
      rw [orient,ite_eq_right h]; exact (by simpa using e.symm : P.ω₂ = -(-z*P.ω₁))⟩


variable {P} {τ : ℍ} (e : P.ω₂ = orient P (τ * P.ω₁))

lemma orient_smul (P : Pair) (n : ℤ) (z : ℂ) :
    ∃ m : ℤ, (n : ℂ) * orient P z = m * z := by
  rw [orient]
  split
  · exact ⟨n,rfl⟩
  · exact ⟨-n,by push_cast; ring⟩

lemma orient_invol (P : Pair) (z : ℂ) : orient P (orient P z) = z := by
  unfold orient
  split <;> simp

include e

lemma scale : LatticeScale (stdPair τ) P P.ω₁ where
  ne := w_ne P
  mem z := by
    rw [_root_.PeriodPair.mem_lattice,mem_lat]
    constructor
    · rintro ⟨m,n,h⟩
      obtain ⟨k,g⟩ := orient_smul P n (τ * P.ω₁)
      rw [e,g] at h
      exact ⟨k,m,mul_left_cancel₀ (w_ne P) (by linear_combination h)⟩
    · rintro ⟨n,m,rfl⟩
      obtain ⟨k,g⟩ := orient_smul P n P.ω₂
      rw [show orient P P.ω₂ = τ * P.ω₁ from (congrArg _ e).trans (orient_invol ..)] at g
      exact ⟨m,k,by linear_combination -g⟩

lemma div_off {z : ℂ} (hz : z ∉ P.lattice) : z/P.ω₁ ∉ lat τ := by
  rwa [← (scale e).mem, mul_div_cancel₀ _ (w_ne P)]

open Cubic

lemma primitive : PrimitiveWP P (quasi τ P.ω₁) := by
  intro z hz
  have g := (scale e).X (z/P.ω₁)
  rw [mul_div_cancel₀ _ (w_ne P)] at g
  rw [g]
  have ho := div_off e hz
  have ds := (hasDerivAt_id' z).div_const P.ω₁
  convert! ((((L_joint ho).slice.differentiableAt.hasDerivAt.comp z ds).add
    (ds.const_mul (eta τ))).div_const P.ω₁) using 1
  rw [← deriv_L_defect ho]
  ring


def shifts (τ : ℍ) (P : Pair) : Fin 2 → ℂ :=
  ![eta τ / P.ω₁, orient P (τ * (eta τ / P.ω₁) - tatePeriod / P.ω₁)]

lemma shifts_spec : Quasis P (shifts τ P) := by
  intro Z hZ z hz
  let D w := Z w - quasi τ P.ω₁ w
  have da (w) (hw : w ∉ P.lattice) : HasDerivAt D 0 w := by
    simpa using! ((hZ w hw).sub (primitive e w hw))
  have jump (t) (ht : t ∈ P.lattice) :
      Z (z+t) - Z z = quasi τ P.ω₁ (z+t) - quasi τ P.ω₁ z :=
    sub_eq_sub_iff_sub_eq_sub.mpr (P.isClosed_lattice.isOpen_compl.is_const_of_deriv_eq_zero
      (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
        (Set.countable_coe_iff.mp (inferInstance : Countable P.lattice))).2
      (fun w hw => (da w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (da w hw).deriv)
      ((add_mem_cancel_right ht).not.mpr hz) hz)
  constructor
  · rw [← sub_eq_iff_eq_add',jump _ P.ω₁_mem_lattice]
    rw [quasi,quasi,add_div z,div_self (w_ne P),L_one (div_off e hz)]
    simp [shifts]
    ring
  · have vertical (w) (hw : w ∉ P.lattice) :
        quasi τ P.ω₁ (w+τ*P.ω₁) - quasi τ P.ω₁ w = τ * (eta τ / P.ω₁) - tatePeriod / P.ω₁ := by
      rw [quasi,quasi,add_div w,mul_div_cancel_right₀ _ (w_ne P),L_tau (div_off e hw)]
      ring

    rw [← sub_eq_iff_eq_add',jump _ P.ω₂_mem_lattice]
    dsimp [shifts]
    unfold orient at e ⊢
    split at e
    · rename_i h
      rw [ite_eq_left h,e]
      exact vertical z hz
    · rename_i h
      rw [ite_eq_right h]
      have g := vertical (z+P.ω₂) ((add_mem_cancel_right P.ω₂_mem_lattice).not.mpr hz)
      rw [show z + P.ω₂ + τ*P.ω₁ = z by rw [e]; ring] at g
      linear_combination -g

lemma shifts_eq {q : Fin 2 → ℂ} (h : Quasis P q) : q = shifts τ P := by
  obtain ⟨ha,hb⟩ := shifts_spec e _ (primitive e) _ P.ω₁_div_two_notMem_lattice
  obtain ⟨ha',hb'⟩ := h _ (primitive e) _ P.ω₁_div_two_notMem_lattice
  funext i
  fin_cases i
  · exact add_left_cancel (ha'.symm.trans ha)
  · exact add_left_cancel (hb'.symm.trans hb)

lemma legendre {q : Fin 2 → ℂ} (h : Quasis P q) :
    (quasiTable P q).det = if 0 < (P.ω₂/P.ω₁).im then -tatePeriod else tatePeriod := by
  rw [shifts_eq e h,det_fin_two]
  dsimp [quasiTable,shifts]
  have := w_ne P
  unfold orient at e ⊢
  split <;> (rename_i h; simp only [h, ite_true, ite_false] at *; rw [e]; field_simp; ring)

end Width

open AGp Groups

namespace FullPeriods

variable [ExpTheory] {A : AGp (Sp qbar)} {v : A.ratLie}
variable {P : Pair} {q : Fin 2 → ℂ}

lemma mark (ha : EllipticCurve A) (p : FullPeriods fiber v P) (q : Fin 2 → ℂ) :
    ∃ m : A.Mark fiber (Fin 2), m.Integral ∧
    ∀ i, m.real (Pi.single i 1) = quasiTable P q 0 i • A.extend fiber v := by
  obtain ⟨e,he⟩ := coordinates ha.2 p.ne fiber
  let u := (e.restrictScalars ℤ).ofSubmodules P.lattice (A.lattice fiber)
    (by
      ext x
      obtain ⟨z,rfl⟩ := e.surjective x
      rw [show e z ∈ A.lattice fiber ↔ z ∈ P.lattice by rw [he,p.periods]]
      exact ⟨fun ⟨y,hy,ey⟩ => (e.injective ey) ▸ hy, fun hz => ⟨_,hz,rfl⟩⟩)
  let b := P.latticeBasis.map u
  have hb := ha.1.mark_integral b
  refine ⟨_,hb,fun i => ?_⟩
  rw [Mark.real_single,← Mark.coe_basisInt _ hb,AbVar.mark_basisInt]
  rw [show b i = u (P.latticeBasis i) from P.latticeBasis.map_apply ..]
  change e _ = _
  rw [he]
  fin_cases i <;> simp [quasiTable]

lemma lifts [Analytic.ExtendContinuous] [Cubic.GeoConn] [HomTheory]
    (ha : EllipticCurve A) (p : FullPeriods fiber v P) (hq : Quasis P q)
    (E : A.VecExt) :
    ∃ v' : Fin 2 → E.total.Lie fiber,
      (∀ i, v' i ∈ E.total.lattice fiber) ∧
      (∀ i, E.p.d fiber (v' i) = quasiTable P q 0 i • A.extend fiber v) ∧
      (∀ L, ∃ c : Fin 2 → qbar, ∀ i, extendDual fiber L (v' i) =
        ∑ j, (c j : ℂ) * quasiTable P q j i) := by
  obtain ⟨τ,e⟩ := Width.width P
  obtain rfl := Width.shifts_eq e hq
  obtain ⟨C,d,i,t,h⟩ := p.model ha.1 ha.2
  have latt := (C.full d fiber).same h
  have pattern : C.Pattern fiber τ P.ω₁ :=
    ⟨Width.w_ne P,fun z => by rw [latt]; exact (Width.scale e).mem z⟩
  obtain ⟨s,hs⟩ := C.tangent_std d i pattern
  obtain ⟨m,n,um,bm,un,bn,h⟩ := C.lifted E d i pattern s hs
  rw [Cubic.tangent,t] at hs
  rw [hs] at bm
  rw [s.e_eq,hs, ← mul_smul] at bn
  unfold Width.orient at e
  split at e
  · rename_i pos
    refine ⟨![m,n], ?_, ?_, ?_⟩
    · intro j; fin_cases j
      · exact um
      · exact un
    · intro j; fin_cases j
      · exact bm
      · exact bn.trans (congrArg (· • A.extend fiber v) e).symm
    · intro L
      obtain ⟨a,b,hm,hn⟩ := h L
      refine ⟨![a,b],fun j => ?_⟩
      fin_cases j <;> simp [Fin.sum_univ_two,quasiTable,Width.shifts,Width.orient,pos,hm,hn]
      rw [e]
      exact .inl rfl
  · rename_i neg
    refine ⟨![m,-n], ?_, ?_, ?_⟩
    · intro j; fin_cases j
      · exact um
      · exact neg_mem un
    · intro j; fin_cases j
      · exact bm
      · simp [quasiTable,bn,e]
    · intro L
      obtain ⟨a,b,hm,hn⟩ := h L
      refine ⟨![a,b],fun j => ?_⟩
      fin_cases j <;> simp [Fin.sum_univ_two,quasiTable,Width.shifts,Width.orient,neg,hm,hn]
      rw [e]
      ring

variable [RealizationTheory]

lemma oldBasis (x : A.Frame (Fin 2)) (u : Fin 2 → x.E.total.Lie fiber)
    (hu : ∀ i, u i ∈ x.E.total.lattice fiber)
    (h : ∀ i, x.E.p.d fiber (u i) = x.mark.real (Pi.single i 1)) :
    ∃ X : HSys (Fin 2), x.Model X ∧
    ∀ i j, X.P.val i j = (extendBasis fiber x.D).equivFun (u j) i := by
  obtain ⟨X,hX,-⟩ := x.exists_model
  refine ⟨X,hX,fun i j => ?_⟩
  have cast : (fun i => ((Pi.single j 1 : Fin 2 → ℚ) i : ℚ) : Fin 2 → ℂ) = Pi.single j 1 := by
    funext k; by_cases h : k=j <;> simp [h]
  have m := hX.mem (Pi.single j 1)
  rw [cast] at m
  have eq := (x.E.bijective_dQ fiber).1 (a₁ := ⟨_,m⟩) (a₂ := ⟨_,lattice_le_latticeQ (hu j)⟩)
    (Subtype.ext ((hX.proj _).trans ((x.mark.period_single j).trans
      ((x.mark.real_single j).symm.trans (h j).symm))))
  rw [← show x.dr _ = u j from congrArg Subtype.val eq, Frame.dr, LinearEquiv.apply_symm_apply]
  simp


lemma comparison [Analytic.ExtendContinuous] [Cubic.GeoConn] [HomTheory]
    (ha : EllipticCurve A) (p : FullPeriods fiber v P) (hq : Quasis P q) :
    ∃ (f : A.Frame (Fin 2)) (X : HSys (Fin 2)), f.mark.Integral ∧
      (∀ i, f.mark.real (Pi.single i 1) = quasiTable P q 0 i • A.extend fiber v) ∧
      f.Model X ∧ X.P.val = quasiTable P q := by
  obtain ⟨m,hm,bm⟩ := p.mark ha q
  obtain ⟨x⟩ := (RealizationTheory.abelian ha.1).exists_frame (Fin 2) (by simp [ha.2])
  let x : A.Frame (Fin 2) := {x with mark := m}
  obtain ⟨u,hu,h,rows⟩ := p.lifts ha hq x.E
  have h' (i) := (h i).trans (bm i).symm
  choose c hc using fun i => rows (x.D.coord i)
  let C := Matrix.of c
  let C' := (algebraMap qbar ℂ).mapMatrix C
  obtain ⟨X,hX,e⟩ := oldBasis x u hu h'
  have eq : X.P.val = C' * quasiTable P q := by
    ext i j
    rw [e]
    have := hc i j
    rw [extendDual_coord] at this
    exact this

  have det := X.P.det_ne_zero
  rw [eq,det_mul,mul_ne_zero_iff] at det
  have un : IsUnit C := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
    apply (map_ne_zero_iff _ (algebraMap qbar ℂ).injective).mp
    rw [RingHom.map_det]; exact det.1))
  let D := (Pi.basisFun qbar (Fin 2)).map ((C.toLinearEquiv' un.invertible).trans x.D.equivFun.symm)
  let y : A.Frame (Fin 2) := {x with D := D}
  obtain ⟨Y,hY,ey⟩ := oldBasis y u hu h'
  refine ⟨y,Y,hm,bm,hY,?_⟩
  apply ((isUnit_iff_isUnit_det C').mpr (isUnit_iff_ne_zero.mpr det.1)).mul_right_inj.mp
  rw [← eq]
  ext i j
  let coord := (extendBasis fiber x.D).coord i
  have read (k) : coord (extendBasis fiber D k) = C' i k := by
    rw [extendBasis_apply]
    change (extendBasis fiber x.D).equivFun _ _ = _
    rw [equivFun_extend,Sp.toRingHom_pt,Basis.map_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    change (algebraMap qbar ℂ) ((C *ᵥ _) i) = (algebraMap qbar ℂ) (C i k)
    simp
  rw [mul_apply,e]
  have expand := congrArg coord ((extendBasis fiber y.D).sum_equivFun (u j))
  rw [map_sum] at expand
  refine Eq.trans ?_ expand
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ey,map_smul,read,smul_eq_mul,mul_comm]


end FullPeriods

theorem QuasiTheory.assemblyStep
    [ExpTheory] [Analytic.ExtendContinuous] [Cubic.GeoConn] [HomTheory] [RealizationTheory] :
    QuasiTheory where
  periods ha _ := FullPeriods.exists_pair fiber ha.1 ha.2
  primitive P :=
    let ⟨_,e⟩ := Width.width P
    ⟨_,Width.primitive e⟩
  quasis P :=
    let ⟨_,e⟩ := Width.width P
    ⟨_,Width.shifts_spec e, fun _ => Width.shifts_eq e⟩
  legendre {P} :=
    let ⟨_,e⟩ := Width.width P
    Width.legendre e
  algebraic ha _ _ p := by
    obtain ⟨h,g⟩ := FullPeriods.rational ha.1 ha.2 p
    rw [Sp.toRingHom_pt] at h g
    obtain ⟨z,h⟩ := h
    obtain ⟨w,g⟩ := g
    rw [← h,← g]
    exact ⟨z.prop,w.prop⟩
  comparison ha := FullPeriods.comparison ha
  curve hp hq := by
    obtain ⟨C,d,h⟩ := Cubic.of_coefficients (s := fiber)
      (by rw [Sp.toRingHom_pt]; exact ⟨⟨_,hp⟩,rfl⟩)
      (by rw [Sp.toRingHom_pt]; exact ⟨⟨_,hq⟩,rfl⟩)
    exact ⟨_,C.curve d,_,h⟩

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
