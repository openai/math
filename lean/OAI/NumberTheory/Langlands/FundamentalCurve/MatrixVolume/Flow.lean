module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Tick

/-! Locally Lipschitz ultralimit evolution. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


open Discrete

/-- The limit process: grow slots on a varying background of old vertices. -/
structure Flow (A : StarSubalgebra ℝ (Mat n)) (a : ℝ) (V : Volume n) (ι κ S : Type) where
  laws : Laws A a V
  u : Ultrafilter S
  N : S → κ → ℕ
  big : ∀ j, Tendsto (fun s => N s j) u atTop
  old : S → Type
  [fin : ∀ s, Fintype (old s)]
  row : ∀ s, Rows n ι (old s)
  bounded : ∃ C, ∀ᶠ s in u, Rows.Bound A (row s) C

attribute [instance] Flow.fin

variable {S : Type}

namespace Flow
variable (F : Flow A a V ι κ S)

def step (s : S) (H : space A (ι ⊕ κ)) (p : κ → ℕ) :=
  V.run a (F.row s) (F.N s) H.val p

def f := limit F.u F.N F.step

lemma ok : ∀ᶠ s in F.u, Rows.Ok A (F.row s) := by
  obtain ⟨_,h⟩ := F.bounded
  exact h.mono fun _ hs => hs.ok

variable [Fintype ι] [Fintype κ]

lemma evolution : Evolution (F.u : Filter S) F.N F.step := by
  obtain ⟨C,h⟩ := F.bounded
  refine ⟨F.big, ?_, ?_, ?_⟩
  · intro H
    obtain ⟨M,_,hm⟩ := F.laws.row_bound (ι := ι ⊕ κ) (C + Fintype.card κ) ‖H‖
    exact ⟨M,h.mono fun s hs p hp => hm (hs.run hp) (herm H) le_rfl⟩
  · intro R
    obtain ⟨M,hM,hm⟩ := F.laws.row_lip (ι := ι ⊕ κ) (C + Fintype.card κ) R
    exact ⟨M,hM,h.mono fun s hs p hp H K hH hK => hm (hs.run hp) (herm H) (herm K) hH hK⟩
  · intro R
    obtain ⟨B,hB,hb⟩ := bound_family _ (continuous_width (n := n) (ι := ι ⊕ κ) a) R
    have hc : Continuous (fun H : Sq n (ι ⊕ κ) => fun i =>
        H + (1:ℝ) • sqr (column H i)) := by
      unfold sqr column
      fun_prop
    obtain ⟨R',_,hr⟩ := bound_family _ hc R
    obtain ⟨M,hM,hm⟩ := F.laws.row_bound (ι := ι ⊕ κ) (C + Fintype.card κ) (max R R')
    have hN : ∀ᶠ s in F.u, ∀ j, B < F.N s j := eventually_all.mpr fun j =>
      (tendsto_natCast_atTop_atTop.comp (F.big j)).eventually (eventually_gt_atTop B)
    refine ⟨B*M+M,by positivity,?_⟩
    filter_upwards [h,hN] with s hs hN H hH p hp j
    have hj := hB.trans_lt (hN j)
    unfold step
    rw [F.laws.difference_run hs.ok (herm H) p j (by exact_mod_cast hj)]
    have hw : |width a H.val (.inr j)| ≤ B := hb H.val hH _
    refine (abs_sub ..).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul hw (hm (hs.run hp) (herm H) (le_max_of_le_left hH)) (abs_nonneg _) hB
    · have ht : 0 < width a H.val (.inr j) + F.N s j := by linarith only [(abs_le.mp hw).1,hN j]
      have hd := (hs.run hp).ok.herm (herm H) a
      have hx := F.laws.column_probe hs.ok (F.N s) p (herm H) j
      rw [abs_of_nonneg (F.laws.loss_nonneg hd hx ht.le)]
      refine (F.laws.loss_forward hd hx ht one_pos).trans ?_
      rw [F.laws.probe_step, div_one]
      refine (sub_le_self _ (F.laws.range hd).1).trans ((le_abs_self _).trans ?_)
      exact hm (hs.run hp) ((herm H).add (((herm H).column _).sqr.smul _))
        (le_max_of_le_right (hr _ hH _))

lemma lip : LocallyLipschitz F.f := F.evolution.lip_limit

lemma converge {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {p} (hp : Approx (F.u : Filter S) F.N p t)
    (H : space A (ι ⊕ κ)) {d} (hd : ∀ᶠ s in F.u, Herm A (d s))
    (h : Tendsto d F.u (𝓝 H.val)) :
    Tendsto (fun s => V.run a (F.row s) (F.N s) (d s) (p s)) F.u (𝓝 (F.f (H,t))) := by
  classical
  let x : S → space A (ι ⊕ κ) := fun s => if hs : Herm A (d s) then hs.vec else 0
  have he : ∀ᶠ s in F.u, (x s).val = d s := hd.mono fun s hs => by simp [x,hs]
  have hx : Tendsto x F.u (𝓝 H) := tendsto_subtype_rng.mpr (h.congr' (he.mono fun _ e => e.symm))
  refine (F.evolution.tendsto ht hp hx).congr' ?_
  exact he.mono fun _ e => by dsimp [step]; rw [e]

lemma limit_zero (H : space A (ι ⊕ κ)) :
    Tendsto (fun s => V.v ((F.row s).mat a (H.val.submatrix Sum.inl Sum.inl)))
      F.u (𝓝 (F.f (H,0))) :=
  (F.evolution.tendsto (left_mem_Icc.mpr zero_le_one) (.zero ..)
    (tendsto_const_nhds (x := H))).congr' (F.ok.mono fun _ hs =>
      F.laws.run_zero hs _ (herm H))

lemma converge_zero (H : space A (ι ⊕ κ)) {d}
    (hd : ∀ᶠ s in F.u, Herm A (d s))
    (h : Tendsto d F.u (𝓝 (H.val.submatrix Sum.inl Sum.inl))) :
    Tendsto (fun s => V.v ((F.row s).mat a (d s)))
      F.u (𝓝 (F.f (H,0))) := by
  let D := H.val.submatrix Sum.inl Sum.inl
  obtain ⟨R,hR⟩ := exists_gt ‖D‖
  obtain ⟨C,hC⟩ := F.bounded
  obtain ⟨K,_,hk⟩ := F.laws.row_lip (ι := ι) C R
  apply (F.limit_zero H).congr_dist
  have hh : Tendsto (fun s => K * dist D (d s)) F.u (𝓝 0) := by
    simpa [D] using ((tendsto_const_nhds (x := D)).dist h).const_mul K
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh
  filter_upwards [hC,hd,h.norm.eventually (ge_mem_nhds hR)] with s hs hd he
  exact hk hs ((herm H).submatrix _) hd hR.le he

end Flow

def Flow.plain (ι : Type) [Fintype ι] (L : Laws A a V)
    (u : Ultrafilter S) (N : S → κ → ℕ)
    (big : ∀ j, Tendsto (fun s => N s j) u atTop) :
    Flow A a V ι κ S where
  laws := L
  u := u
  N := N
  big := big
  old := fun _ => ι
  row := fun _ => Rows.plain n ι
  bounded := ⟨_,Eventually.of_forall fun _ => Rows.bound_plain A ι⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
