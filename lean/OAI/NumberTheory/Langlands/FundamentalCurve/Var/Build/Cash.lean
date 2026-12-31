module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Sides
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Tender
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Gauge


/-!
# Issuing badge currency
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}

private lemma sym_wave (T : System t) (x : ℝ) :
    ∃ P, T.pure P ∧ T.coord P = x • 1 ∧ P.rev = P := by
  let A : T.M.Mat := (x/2) • 1
  obtain ⟨P,p,z⟩ := T.wave.onto A.property
  refine ⟨_,T.wave.add p (T.wave.rev p),ModeAlg.Mat.ext ?_,by simp [add_comm]⟩
  simp [z,A,← add_smul]

open Sum Classical
variable [Ready t] [Serre.Available.{0}]

private lemma mint_side (j : Sides T.M) {v : ℝ} (pos : 0 < v) :
    ∃ c : Chip T Unit, c.k = v ∧ 0 < c.bonus ∧ c.many = false ∧
      (c.ray ()).tip = lead j • 1 ∧ (lead j = 0 → Quiet c) ∧
      ∃ s : Stock T c.layout, len _ s.pay = 1 := by
  rcases j with j | j
  · obtain ⟨r,tip,_,cost⟩ := gauge (T := T) false 1 zero_lt_one 0
    have live : Tendsto (charge (fun _ : Unit ↦ r)) later atTop := by
      apply H_large.congr'
      filter_upwards [cost] with i e; simp [charge,e]
    let c := mintActive live le_rfl pos
    have z : YieldFull T c.layout v := by
      simpa [c,mintActive] using Chip.full_single (c := c) rfl rfl (mint_grows live v)
    obtain ⟨Y,l,s⟩ := tender (c := c) (fun _ ↦ rfl) z pos
    exact ⟨c.pad Y,rfl,mul_pos zero_lt_one l,rfl,tip.trans (one_smul _ _).symm,
      by simp [lead],s⟩
  · let c := passive T Unit pos
    obtain ⟨Y,l,s⟩ := tender (c := c) (fun _ ↦ rfl) (passive_yield pos) pos
    exact ⟨c.pad Y,rfl,mul_pos zero_lt_one l,rfl,(zero_smul _ _).symm,
      fun _ ↦ ⟨fun _ ↦ rfl,rfl,fun _ ↦ rfl⟩,s⟩

lemma issue_coin (T : System t) : ∃ C : Coin T (Sides T.M), C.Calibrated := by
  choose q pure coord sym using sym_wave T
  let near (j k : Sides T.M) := if j = k then 0 else q (linkLocal j k)
  let P := q (2/3)
  let far (j k : Sides T.M) :=
    Sum.elim (fun _ ↦ 0) (fun _ ↦ Sum.elim (fun _ ↦ 0) (fun _ ↦ P) k) j
  let x := T.M.mass * P.moment
  let v j := T.a * linkLocal j j + toll near j + toll far j
  have vp j : 0 < v j := by
    refine add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos T.M.a_pos ?_) (Finset.sum_nonneg fun _ _ ↦ LProfile.moment_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ LProfile.moment_nonneg _)
    cases j <;> norm_num [linkLocal]
  choose pin amt bonus f tip quiet g using fun j ↦ mint_side j (vp j)
  obtain ⟨X,b,good,one⟩ := collect g
  let C : Coin T (Sides T.M) :=
    ⟨pin,near,far,f,by
      intro j k; dsimp only [near]
      split
      · exact T.wave.zero
      · exact pure _,
     by
      rintro (_ | _) (_ | _) <;> try exact T.wave.zero
      exact pure _,
     by
      intro j k; dsimp only [near]
      by_cases h : j = k
      · simp [h]
      · rw [ite_eq_right h,ite_eq_right (Ne.symm h),linkLocal_symm,sym],
     by rintro (_ | _) (_ | _) <;> simp [far,P,sym],
     by simp [near], by
      rintro (j | j) k n
      · exact (n rfl).elim
      · exact quiet (inr j) rfl,
     X,b,good,one,bonus,x/T.a⟩
  refine ⟨C,tip,?_,?_,amt,?_⟩
  · intro j k n
    change T.coord (near k j) = _
    simp [near, Ne.symm n,linkLocal_symm k j,coord]
  · rintro (_|_) (_|_) <;> simp [C,far,P,coord,linkRemote]
  · intro j
    change toll far j = T.a * (x / T.a) * _
    rw [mul_div_cancel₀ _ T.M.a_pos.ne']
    cases j <;> simp [toll,far,x,lead,Sides]

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
