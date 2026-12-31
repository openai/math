module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Ember
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Mild
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Spark
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Weft

/-!
# Heat of the rod kernel
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology Module LieAlg
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {J : Wheel G V} {B : Belt (Stage G)} {x : Stage G}
open scoped Analysis.Langlands.Frobenius

variable {d : UDual G → ℝ} {f : ℝ → G → ℝ}

private lemma mild_baton (S : Smoke d) {p} (m : Mild d p) (i) (u : Stage G) :
    Mild d (fun X => ‖baton X (p X) i u‖) := by
  refine ((S.diff (u i).2).add
    ((m.mul (Mild.const S.nonneg (u i).1)).abs.mul S.dim)).norm_mono (fun X => ?_)
  unfold baton
  refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (one_bound _) (abs_nonneg _)

private lemma mild_jump (S : Smoke d) {M : ∀ X : UDual G, X.Mat}
    (m : Mild d (fun X => ‖M X‖)) (i j) (u : Stage G) :
    Mild d (fun X => ‖jump X (d X) i j u (M X)‖) := by
  have a := Mild.self S.nonneg
  exact ((m.mul (mild_baton S a i u)).add
    ((mild_baton S (a.add (Mild.const S.nonneg 1)) j u).mul m)).norm_mono
      (fun X => (norm_sub_le ..).trans (add_le_add (norm_mul_le ..) (norm_mul_le ..)))

private abbrev Wire (d : UDual G → ℝ) :=
  {M : ∀ X : UDual G, X.Mat // Mild d (fun X => ‖M X‖)}

variable {i j : Vertex} {s : ℝ}

private structure Hearth (B : Belt (Stage G)) (i j : Vertex) (s : ℝ) (x : Stage G) : Prop where
  sep : 2*s ≤ logR j x - logR i x
  pos : 0 ≤ logR j x
  fan : ∀ X k, Fan B x X k

private lemma wire_weft [IsCompactLie G] (F : Framed B) (S : Smolders d f) (p : 0 < s) (i j : Vertex) :
    Weft B {x | Hearth B i j s x}
      (fun (w : Wire d) X => spark i j s X (d X) (row X (f s)) (w.val X)) where
  silk x h w X := spark_silk _ _ _ _ _ _ (Hearth.fan h X) _
  turn w u :=
    ⟨⟨_,mild_jump S.toSmoke w.property i j u⟩,fun x h X =>
      spark_crank _ _ _ _ _ _ F (Hearth.fan h X) _ _⟩
  bound w := by
    refine ⟨_,(S.dim.mul (w.property.mul (S.row_mild p))).damp S.summable p,
      fun x h X => ?_⟩
    rw [spark_eq, Real.norm_eq_abs, abs_mul, attenuation,
      abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) ?_ (abs_nonneg _) (Real.exp_pos _).le
    · have a := Hearth.sep h
      have g := mul_le_mul_of_nonneg_left
        (show s ≤ logR j x - logR i x - s by linarith) (S.nonneg X)
      linarith [Hearth.pos h]
    · refine (lit_bound ..).trans_eq ?_
      rw [norm_flank]

private def beam (f : ℝ → G → ℝ) (i j) (x : Stage G) :=
  rod f (logR i x) (logR j x) (facing i x) (facing j x)

private lemma beam_inv [IsCompactLie G] (S : Smolders d f) (p : 0 < s) (h : Hearth B i j s x) :
    (beam f i j x)⁻¹ = ∑' X, spark i j s X (d X) (row X (f s)) 1 x := by
  have k : s < logR j x - logR i x := by linarith [h.sep]
  rw [beam,rod,inv_div,div_eq_mul_inv,mul_comm,← Real.exp_neg]
  refine (((S.invert p k _).mul_left _).congr_fun (fun X => ?_)).tsum_eq.symm
  rw [spark_eq,mul_one,mul_inv_rev,inv_inv,map_mul,← mul_assoc,← Real.exp_add,
    neg_mul,← sub_eq_add_neg]
  rfl

private lemma higher (ij : i < j) : logR i (0 : Stage G) < logR j (0 : Stage G) := by
  rw [← Real.exp_lt_exp,exp_logR,exp_logR,radius_zero,radius_zero]
  exact refR_mono ij

private lemma higher_near (ij : i < j) : ∀ᶠ x : Stage G in 𝓝 0, logR i x < logR j x :=
  (logR_continuous i).continuousAt.eventually_lt
    (logR_continuous j).continuousAt (higher ij)

private lemma hearth (ij : i < j) (W : Blows G B) :
    ∃ s, 0 < s ∧ ∀ᶠ x in 𝓝 0, Hearth B i j s x := by
  have h : 0 < logR j (0 : Stage G) := by
    have g := higher (G:=G) (show 0 < j from (Fin.zero_le i).trans_lt ij)
    rwa [show logR 0 (0 : Stage G) = 0 by simp [logR,refR]] at g
  obtain ⟨r,p,k⟩ := exists_between (sub_pos.mpr (higher (G:=G) ij))
  refine ⟨r/2,half_pos p,?_⟩
  filter_upwards [W, ((logR_continuous j).sub (logR_continuous i)).continuousAt.eventually
    (le_mem_nhds k), (logR_continuous j).continuousAt.eventually (le_mem_nhds h)]
    with x fan sep pos
  exact ⟨by rw [show 2*(r/2) = r by ring]; exact sep,pos,fan⟩

variable [IsCompactLie G]

private lemma fire (Jp : Jumps) (F : Framed B) (W : Blows G B)
    (S : Smolders d f) (R : Rods f) (A : Angular J)
    (sq : ∀ X {t}, 0 < t → row X (f t) ≠ 0 → SquareLaw J X (d X)) (ij : i < j) :
    Strut B J i j (beam f i j) := by
  obtain ⟨s,p,h⟩ := hearth ij W
  let w : Wire d := ⟨fun _ => 1,S.dim.norm_mono (fun X => one_bound X)⟩
  have K := wire_weft F S p i j
  have e : (fun x => (beam f i j x)⁻¹) =ᶠ[𝓝 0]
      fun x => ∑' X, spark i j s X (d X) (row X (f s)) (w.val X) x :=
    h.mono (fun _ l => beam_inv S p l)
  have u : IsUnit (B 0) := by
    rw [show B 0 = 1 from ContinuousLinearMap.ext F.at_zero]
    exact isUnit_one
  have length : ∀ᶠ x : Stage G in 𝓝 0, radius j x - radius i x ≤ beam f i j x := by
    filter_upwards [higher_near ij] with x k
    rw [← exp_logR,← exp_logR]
    exact R.lower k ..
  refine ⟨?_,length,?_,?_,?_⟩
  · have q := (K.silk_tsum h F.silk u w).congr e.symm
    have l := length.self_of_nhds
    rw [radius_zero,radius_zero] at l
    have a : 0 < beam f i j 0 := (sub_pos.mpr (refR_mono ij)).trans_le l
    simpa using q.inv (inv_ne_zero a.ne')
  · filter_upwards [higher_near ij] with x k a
    rw [← exp_logR,← exp_logR, beam, facing, facing,a]
    exact R.diag k _
  · intro x y a b; simp [beam,logR,facing,a,b]
  · intro g
    filter_upwards [eventually_eventually_nhds.mpr h, eventually_eventually_nhds.mpr e,
      F.silk.near,F.silk.cont.eventually (Units.isOpen.mem_nhds u)] with x l m b k v
    rw [gen_congr _ _ _ m,K.gen_tsum l b k]
    exact (tsum_congr (fun X =>
      spark_gen _ _ _ _ _ _ Jp F b (l.mono fun _ a => a.fan X) A (sq X p) g v)).trans tsum_zero

public theorem flame (W : Wind) (S : Smolder) (Jp : Jumps)
    (P : Factor) (f : ℝ → P.A → ℝ) (O : Orbit P f) (R : Rods f) :
    Nonempty (Struts P.j) := by
  obtain ⟨B,F,H⟩ := W P.A
  have build (i j : Vertex) (ij : i < j) :=
    fire Jp F H (S P f O) R P.angular O.square ij
  refine ⟨B,F,_,_,_,build 0 1 (by decide),build 1 2 (by decide),build 0 2 (by decide),?_⟩
  filter_upwards [higher_near (show (0:Vertex) < 1 by decide),
    higher_near (show (1:Vertex) < 2 by decide)] with x h k
  exact R.triangle h k _ _ _

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
