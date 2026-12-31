module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Actor
import OAI.ArithmeticGeometry.Langlands.DirectedLengthGap
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Column

/-!
# The sector fee from dispatches

Prepare exact cast and apply Film. This reduces the geometry theorem
to producing Actors.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

open ArithmeticGeometry.Langlands

open Fr Matrix Rates Period Digit Real

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "R" => FrameC p
local notation "A" => AinfC p

lemma rat_mem_columns {g : GL ι ℚ_[p.val]} {x : ι → ℚ_[p.val]} (hx : x ∈ Period.lat g) :
    algebraMap _ R ∘ x ∈ columnsOf (Fr.rat g) := by
  let y := (lin g).symm x
  let c (i : ι) : ℤ_[p.val] :=
    ⟨y i, (norm_le_pi_norm y i).trans (mem_lat.mp hx)⟩
  refine ⟨algebraMap _ A ∘ c, ?_⟩
  rw [cols_apply]
  have hc : algebraMap A R ∘ algebraMap _ A ∘ c = algebraMap _ R ∘ y :=
    funext fun _ => algebraMap_padic _
  rw [hc]
  have hl := (lin g).apply_symm_apply x
  conv_rhs => rw [← hl, lin_apply]
  exact (funext ((algebraMap _ R).map_mulVec g.val y)).symm

lemma Permits.columns {g g' : GL ι ℚ_[p.val]} {c : ℚ}
    (h : Permits g g' c) :
    (columnsOf (Fr.rat g)).map (c • LinearMap.id) ≤ columnsOf (Fr.rat g') := by
  rw [columnsOf, ← LinearMap.range_comp]
  rintro _ ⟨x, rfl⟩
  rw [← (Pi.basisFun A ι).sum_repr x, map_sum]
  apply sum_mem
  intro i _
  rw [map_smul, Pi.basisFun_apply]
  apply Submodule.smul_mem
  have eq : cols (Fr.rat g).val (Pi.single i 1) = algebraMap _ R ∘ (ratCol g i).val := by
    rw [cols_single]
    change _ = _ ∘ lin g (Pi.single i 1)
    rw [lin_apply]
    simp only [Matrix.mulVec_single_one]
    rfl
  have eq2 : algebraMap _ R ∘ (c • (ratCol g i).val) = c • (algebraMap _ R ∘ _) :=
    funext fun _ => map_rat_smul _ _ _
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, eq, ← eq2]
  exact rat_mem_columns (h _ (ratCol g i).prop)

lemma blank {ρ : Type} [Fintype ρ] (v : ρ → Sheet p ι) (B : Matrix ρ ρ ℚ) :
    Sheet.bill v B 0 = 0 := by
  have e : Sheet.part v B 0 = 0 := by
    funext u
    simp only [Sheet.part, columnFee, boxGap, Pi.zero_apply, zero_div, zero_mul,
      Finset.sum_const_zero, sub_zero]
    rw [boxOut_zero, ENNReal.toReal_zero, mul_zero]
    apply le_sup_of_le_right
    rintro x hx i hi
    have h : sink 0 (v i).U ≤ floorLat 0 (v i).U := le_iSup₂_of_le 0 (by simp) le_rfl
    rw [sink_zero] at h
    exact h (hx i hi)
  simp [Sheet.bill, e]

variable {T : MeterTree} {D L : ℕ} {v : T.Row → Sheet p ι} {a : T.Pool → ℚ}
    {Z : ℝ} {g : T.Dial} {S : Reserve} {u : ℝ} {m : ℤ} {F : T.Tariff}

/-- Switching a scene to like inputs. -/
lemma Scene.switch {d w : T.Pool → ℝ} {X X' : T.Row → Fr p ι}
    (hs : Scene D L m a F X d w)
    (hl : ∀ q, T.level q ≤ L → ∀ l, Like (d q) (X' (q, l)) (X (q, l)))
    (hw : ∀ q, w q ≤ d q) : Scene D L m a F X' d w := by
  obtain ⟨h, Y, hy, hu, hp⟩ := hs
  exact ⟨h, Y, hy, fun b q hq => ((hl q hq _).mono (hw q)).trans (hu b q hq),
    fun b q hq => (hp b q hq).congr (hl q hq _) (hl q hq _) (.refl _) (.refl _)⟩

lemma Allowed.peak_need (hg : Allowed Z g S L) (q : T.Pool) (hq : T.level q ≤ L) :
    need S q ≤ S.cap 0 := by
  cases q with
  | none => exact le_rfl
  | some e => exact hg.peak e.path.length (Nat.le_of_succ_le hq)

lemma Allowed.charge (hg : Allowed Z g S L) (q : T.Pool) (hq : T.level q ≤ L) :
    g.2 q + need S q ≤ Z :=
  (add_le_add (hg.normal q).2 (hg.peak_need q hq)).trans hg.room

variable [DegreeAPI p] [SpanAPI p]

lemma fires_ready (act : Acting p ι T)
    (hc : Clear Z v a) (hg : Allowed Z g S L)
    (hu : u ∈ slit p) (hf : Fires D L v a g S u m F) :
    Ready (T.loom p a) g (F.ticket ((p.val : ℝ)^D) ((p.val : ℝ)^m))
      (exp u) L (fun i => (v i).U) (fun i => (v i).col u) (fun i => (v i).index u) := by
  obtain ⟨K, z, h1, h2, h3, h4⟩ := hc.room
  choose X hX using fun i => (hc.caned i).frame u hu
  have hl (i) : Like (Z*exp (-u)) (X i) ((v i).T.M u) := by
    have h := (hc.caned i).lift u hu
    rw [hX] at h
    exact ⟨span_le.mp h.le, span_le.mp h.ge⟩
  let c : Cast p ι T :=
    ⟨X, fun i => Fr.rat (v i).g, Fr.rat z, a, g, S, D, L, u, m, K, F⟩
  have hl' (q) (hq : T.level q ≤ L) : c.d q ≤ Z*exp (-u) :=
    mul_le_mul_of_nonneg_right (hg.charge q hq) (exp_pos _).le
  have pad : c.Padded := by
    refine ⟨hg.toFits, ?_, ?_, ?_, ?_, h3, h4,
      fun e => (hc.edge e).columns, fun b q => (hc.pair b q).columns, ?_, ?_⟩
    · exact fun q hq => mul_le_mul_of_nonneg_right (hg.peak_need q hq) (exp_pos _).le
    · intro i
      change columnsOf (X i) ≤ (v i).U
      rw [← hX]; exact (hc.caned i).col_le u hu
    · exact fun q l hq => ((hl (q, l)).1.trans (h1 _ _ hu)).mono (hl' q hq)
    · intro i x hx
      exact (h2 i).columns ⟨x, hx, rfl⟩
    · intro b q hq; rw [← mul_assoc]; exact hf.pair b q hq
    · intro e he; rw [← mul_assoc]; exact hf.edge e he
  have hs : Scene D L m a F X c.d c.w :=
    hf.scene.switch (fun q hq l => (hl (q, l)).mono (hl' q hq)) pad.le
  have he : (fun i => (v i).index u) = c.I := by
    funext i
    rw [Sheet.index, ← (hl i).degree (mul_pos hc.pos (exp_pos _))]
    rfl
  have he' : (fun i => (v i).col u) = c.lower := funext hX
  rw [he, he']
  exact Cast.ready act pad hs

lemma fires_fee [Film] (act : Acting p ι T)
    (hc : Clear Z v a) (hg : Allowed Z g S L)
    (hu : u ∈ slit p) (hf : Fires D L v a g S u m F) :
    Sheet.part v ((T.loom p a).top L).mat (mask L (temp g)) u =
      score g L F + exp u * (p.val:ℝ)^m * cost (p.val^D : ℝ) L F := by
  rw [Sheet.part, Film.fee (fires_ready act hc hg hu hf) (exp_pos _), add_sub_cancel_left]
  exact F.bill g hg.le _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree
