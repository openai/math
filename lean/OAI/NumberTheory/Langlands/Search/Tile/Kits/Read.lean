module

public import OAI.NumberTheory.Langlands.Search.Tile.Units
public import OAI.NumberTheory.Langlands.Search.Lift
import OAI.NumberTheory.Langlands.Search.LiftPair
import OAI.NumberTheory.Langlands.Search.IsTupleLift.LiftGrid
import OAI.NumberTheory.Langlands.Search.Packing.Chain
import OAI.NumberTheory.Langlands.PairInd

/-!
# Joint probes from a tuple lift

Put each query indicator on its indicated factor, and the extra score
diagonally. On each factor the board cuts are nested, so fit in a
score and therefore in a grid with the extra score. Lifting gives
the required joint Gaussian realizations.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile.Kits

open Packing Wald

variable {g n k : ℕ} {L S : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice S] [Ranked S] [CutOK S]
  {K : Kits g n k} {w : World g n L} {p : Cfg g n}
  {H : Score L → Score S}

local notation "Fac" => Factor g n
local notation "Q" => Query g n L

omit [CutOK L] [CutOK S] in
private lemma tuple {Λ : ℝ} (h : ExtendsLift Λ H (T g n ^ 3)) :
    ∃ P : (Fac → Score L) → Score S, IsTupleLift Λ P ∧
      ∀ F : Score L, F.L2 → P (fun _ => F) = H F := by
  obtain ⟨P,hP,d⟩ := h
  let e := (Fintype.equivFinOfCardEq (factor_card g n)).symm
  have tp (F G : Fac → Score L) : tuplePair (F ∘ e) (G ∘ e) = tuplePair F G := by
    rw [tuplePair, tuplePair, Fintype.card_fin, factor_card]
    congr 1
    exact e.sum_comp (fun i => (F i).pair (G i))
  refine ⟨fun F => P (F ∘ e), ⟨hP.pos, hP.den_pos, hP.den_one, ?_, ?_⟩,d⟩
  · intro F hF
    rw [hP.law (F := F ∘ e) (fun _ => hF _), tp]
  · intro F G hF hG
    rw [hP.pair (F := F ∘ e) (G := G ∘ e) (fun _ => hF _) (fun _ => hG _), tp]

private def slot (i : Fac) (q : Q) := if i = q.1 then q.2 else ⊥

private def ask (u : ℝ) (q : Q) (i : Fac) := (Score.ind (slot i q)).scale u

private lemma ask_l2 (u) (q : Q) (i) : (ask u q i).L2 :=
  (Score.bounded_ind _).l2.scale' _

private lemma pair_one {u : ℝ} (hu : 0 ≤ u) (q : Q) (V : Fac → Score L) :
    tuplePair (ask u q) V = u * (Score.ind q.2).pair (V q.1) / Fintype.card Fac := by
  rw [tuplePair, Fintype.sum_eq_single q.1]
  · rw [ask, slot, ite_eq_left rfl, Score.scale_pair _ _ hu]
  · intro i hi
    rw [ask, slot, ite_eq_right hi, Score.scale_pair _ _ hu, Score.pair_comm, Score.pair_ind_bot,
      mul_zero]

variable {P : (Factor g n → Score L) → Score S}
  (h : K.Tuned w p) (hf : Fine g n) (pr : IsTupleLift p.Λ P)
include h hf pr

local notation "A" => ask (p.Λ / sd p)

omit [CutOK S] in
private lemma pair_kernel (q q' : Q) : (P (A q)).pair (P (A q')) = K.kernel q q' := by
  have := hf.sd_pos p h.c_pos
  have := pr.pos
  have := pr.den_pos
  have hu : 0 ≤ p.Λ / sd p := by positivity
  rw [pr.pair (ask_l2 _ _) (ask_l2 _ _), pair_one hu, ask, Score.pair_scale _ _ hu,
    Score.ind_pair_ind, slot, kernel]
  split
  · rw [h.gain hf]
    field_simp
  · simp

omit [CutOK S] in
private lemma pair_profile (q : Q) {F : Score L} (hF : F.L2) (b) :
    p.Λ * b * (P (A q)).pair (P (fun _ => F)) = K.load p b F q := by
  have := hf.sd_pos p h.c_pos
  have := pr.pos
  have := pr.den_pos
  have hu : 0 ≤ p.Λ / sd p := by positivity
  rw [pr.pair (G := fun _ => F) (ask_l2 _ _) (fun _ => hF), pair_one hu,
    load, h.gain hf]
  field_simp

omit pr in
public theorem Tuned.canRead (he : ExtendsLift p.Λ H (T g n ^ 3)) :
    ∃ c, K.CanRead w p H c := by
  obtain ⟨P,pr,diag⟩ := tuple he
  refine ⟨fun q => (P (A q)).ge, ?_⟩
  intro r B l b F hb hF
  let I := (K.leaves w B).path l
  let fl : Option I → Fac → Score L :=
    fun t => t.elim (fun _ => F) (fun q => A q.val)
  have hl (t i) : (fl t i).L2 := by
    cases t with
    | none => exact hF
    | some => exact ask_l2 ..
  have hg (i) : Grid.Cogrid (fun t => fl t i) := by
    let x (q : I) := slot i q.val
    have hx (q q') : x q ≤ x q' ∨ x q' ≤ x q := by
      unfold x slot
      split
      next e =>
        split
        next e' => exact h.toOK.chain q.property q'.property (e.symm.trans e')
        exact .inr bot_le
      exact .inl bot_le
    obtain ⟨G,r⟩ := chain_cogrid x hx F
    have a (t) : ∃ f, G.Realizes (fl t i) f := by
      cases t with
      | none => exact ⟨_, r none⟩
      | some q => exact ⟨_, (r (some q)).scale_max _⟩
    choose _ hr using a
    exact Grid.Cogrid.of_realizes hr
  obtain ⟨G,rG⟩ := pr.cogrid hl hg
  let D : Probe S I := ⟨G, pr.joint hl rG, p.Λ * b, mul_pos pr.pos hb⟩
  have cov (i j) : (D.joint.var i).cov (D.joint.var j) = (P (fl i)).pair (P (fl j)) :=
    ((rG i).pair (rG j)).symm
  refine ⟨D, ⟨⟨fun i j => (cov (some i) (some j)).trans (pair_kernel h hf pr i.val j.val)⟩,
    fun i => (rG (some i)).cut_ge, ?_, ?_, ?_⟩⟩
  · intro t
    have e : D.high (p.Λ * b * t) = {x | t ≤ x none} :=
      Set.ext fun _ => mul_le_mul_iff_right₀ D.pos
    rw [e, ← diag F hF]
    exact (rG none).cut_ge t
  · intro i
    rw [Probe.extra, Probe.query, GSpace.Var.cov_smul_right, cov]
    exact pair_profile h hf pr i.val hF b
  · rw [Probe.extra, GSpace.Var.cov_smul_self, cov, pr.pair (hl none) (hl none)]
    change (p.Λ * b)^2 * (tuplePair (ι := Fac) (fun _ => F) (fun _ => F) / _) = _
    rw [tuplePair, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have := pr.pos
    have := pr.den_pos
    field_simp

end OAI.NumberTheory.Langlands.Search.Tile.Kits
