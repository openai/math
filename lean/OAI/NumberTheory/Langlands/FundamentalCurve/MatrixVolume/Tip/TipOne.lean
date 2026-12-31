module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Eliminate

/-! The single-slot critical calculation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


namespace Tip

open Rows

variable (L : Laws A a V)


variable {q : Sq n Unit}

private lemma pivot_one (hp : Pos q) : pivot q () = q := by
  rw [pivot_eq hp]
  exact inverse_eq hp.inverse_mul

private def double (q : Sq n Unit) := attach (q-1) (q-1) (q-1)

private lemma double_herm (h : Herm A q) : Herm A (double q) :=
  (h.sub Herm.one).attach (h.sub Herm.one).over (h.sub Herm.one)

private def solo (L : Laws A a V) (q : Sq n Unit) (N : Unit → ℕ) (j : ℕ) :
    Rows n Unit Unit :=
  fun _ => ticket L q N () j

private lemma tip_eq (hd : Herm A q) (hp : Pos q) (N : Unit → ℕ) (j : ℕ) :
    shortVol L q N () j =
      V.run a (solo L q N j) N (double q) (cutCount N () j) := by
  have he : double q =
      (q-1).submatrix (fun _ => ()) (fun _ => ()) := by
    ext (i|i) (k|k) : 1 <;> try rfl
    exact (hd.sub Herm.one).1.apply ..
  rw [shortVol,pivot_one hp,he]
  have ok : Ok A (plan L q N () j) :=
    Ok.more (fun _ => Ticket.ok_basic ..) (L.ok_special ..)
  exact (L.reindex_rows ok (hd.sub Herm.one) (Equiv.sumComm ..) (fun _ => ())
    (by rintro (i|i) <;> rfl)).symm

private lemma residual_rate (hd : Herm A q) (hp : Pos q) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    width a (q-1 - t • ((q-1) * inverse (interpolate q t) * (q-1)ᴴ)) () =
      rate a q t := by
  have he : t • (q-1) = interpolate q t - 1 := by simp [interpolate_eq]
  rw [(hd.sub Herm.one).1.eq, Matrix.mul_assoc, ← Matrix.mul_smul, ← Matrix.mul_smul,
    he, Matrix.mul_sub, (hp.interpolate ht).inverse_mul, Matrix.mul_one,
    Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel]
  simp [rate,width,tr,trace]

lemma one_small {K : Set (Sq n Unit)} (hc : IsCompact K) (hp : ∀ q ∈ K, Pos q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ q ∈ K, Herm A q → ∀ N : Unit → ℕ, m ≤ N () →
      ∀ j < N (), shortVol L q N () j ≤ ε := by
  by_contra! h
  choose q qk qh N nbig j jlt bad using h
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have big (i : Unit) : Tendsto (fun s => N s i) u atTop :=
    (tendsto_atTop_mono nbig tendsto_id).mono_left (Ultrafilter.of_le _)
  obtain ⟨r,rk,qr⟩ := ultralimit u hc q (Eventually.of_forall qk)
  have hr := isClosed_herm.mem_of_tendsto qr (Eventually.of_forall qh)
  obtain ⟨t,ht,tl⟩ := ultralimit u isCompact_Icc (fun s => (j s : ℝ) / N s ())
    (Eventually.of_forall fun s => frac_mem (jlt s).le)
  let R := rate a r t
  let row s := solo L (q s) (N s) (j s)
  have ok s : Ok A (row s) := fun _ => L.ok_special ..
  have wl : Tendsto (fun s => (row s ()).w) u (𝓝 (-R)) := by
    change Tendsto (fun s => w a (q s) (N s ()) (j s)) _ _
    refine ((tendsto_exitLength (j := j) a qr (big ()) (hp _ rk) ht tl
      (Eventually.of_forall fun s => ⟨hp _ (qk s),jlt s⟩)).neg).congr ?_
    intro s
    unfold w
    ring
  have bound : ∃ C : ℝ, ∀ᶠ s in u, Bound A (row s) C := by
    obtain ⟨C,hC⟩ := exists_gt (-R)
    refine ⟨max 1 C,?_⟩
    filter_upwards [wl.eventually (ge_mem_nhds hC)] with s hs
    refine ⟨ok s,?_,?_⟩
    · rw [Fintype.sum_unique]
      exact le_max_left 1 C
    · rw [Fintype.sum_unique]
      exact le_max_of_le_right ((sub_le_self _ zero_le_one).trans hs)
  let F : Flow A a V Unit Unit ℕ :=
    { laws := L
      u := u
      N := N
      big := big
      old := fun _ => Unit
      row := row
      bounded := bound }
  let H := (double_herm hr).vec
  have app : Discrete.Approx (u : Filter ℕ) N (fun s => cutCount (N s) () (j s)) t := by
    refine ⟨Eventually.of_forall (fun s => cutCount_le (jlt s).le),?_⟩
    rintro ⟨⟩; simpa [Discrete.ratio,cutCount_apply]
  have hlow : ε ≤ F.f (H,t) := by
    refine ge_of_tendsto (F.converge ht app H
      (Eventually.of_forall fun s => double_herm (qh s))
      (tendsto_attach (qr.sub_const _) (qr.sub_const _) (qr.sub_const _))) ?_
    exact Eventually.of_forall fun s => (bad s).le.trans_eq
      (tip_eq L (qh s) (hp _ (qk s)) _ _)
  obtain ⟨G,hg,hf⟩ := F.evaluate (D := r-1) (B := r-1) (double_herm hr) (hp _ rk) ht
  let B := G.val.submatrix Sum.inl Sum.inl
  have hw : width a B () = R := by rw [show B = _ from hg]; exact residual_rate hr (hp _ rk) ht
  have hi : F.f (G,0) ≤ max (R + -R) 0 := by
    refine le_of_tendsto_of_tendsto (F.limit_zero G)
      ((wl.const_add R).max tendsto_const_nhds) (Eventually.of_forall fun s => ?_)
    refine (L.range ((ok s).herm ((herm G).submatrix Sum.inl) _)).2.trans ?_
    rw [Fintype.prod_unique]
    change max (width a ((row s).mat a B) ()) 0 ≤ max (R + _) 0
    rw [width, Rows.mat, of_apply, ite_eq_left rfl, width_entry L.n_pos L.pos.ne' (ok s ())]
    change max (1 * width a B () + _) 0 ≤ _
    rw [one_mul,hw]
  rw [add_neg_cancel,max_self] at hi
  change F.f (H,t) = _ at hf
  rw [hf] at hlow
  exact hε.not_ge (hlow.trans (mul_nonpos_of_nonneg_of_nonpos
    (((hp _ rk).interpolate ht).factor_pos a).le hi))

end Tip
end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
