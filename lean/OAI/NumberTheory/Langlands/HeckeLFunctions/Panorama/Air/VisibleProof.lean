module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama.Air
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Laws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Higher
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama.Tracks

/-!
# Visibility of backgrounds in an open air panorama
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama.Air

open FundamentalCurve Filter
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S T : Scope C}
  {G : Ground} {A : Arena G} {k : Type} [Field k] {ι : Type} {c : Context G.Z}
  {d : T.Dress A k} {D : d.W.Denoms}
  {P : Panorama S T ι (Fin c.n → G.Z)} (h : P.Air d)
include h

lemma pattern (i j : c.Label) (U : Pattern G.Z) :
    (∀ p : Fin c.n → G.Z, 0 < U (i.eval p / j.eval p)) ∨
      P.Often fun p => U (i.eval p / j.eval p) = 0 := by
  by_cases e : i.leg = j.leg
  · have k (p : Fin c.n → G.Z) : i.eval p / j.eval p = i.z / j.z := by
      simp [Context.Label.eval, e, smul_eq_mul]
    rcases (U.nonneg (i.z / j.z)).eq_or_lt with hz | hp
    · exact .inr fun _ => Eventually.of_forall fun p => by dsimp only; rw [k, ← hz]
    · exact .inl fun p => by rw [k]; exact hp
  · right
    let s := (fun t => i.z⁻¹ * t * j.z) '' U.carrier
    have hs : IsCompact s := U.isCompact.image (by fun_prop)
    intro a
    refine (h.escape s hs a).mono fun m hm => ?_
    by_contra hx
    apply hm i.leg j.leg e
    refine ⟨_, U.support_subset hx, ?_⟩
    simp [Context.Label.eval, smul_eq_mul, div_eq_mul_inv, mul_assoc]

variable [d.W.Laws]
  {X Y : d.W.C}

lemma label (i : c.Label) {f : Mor X Y} (hf : d.W.rat f) :
    P.Visible fun p => d.W.tr (i.eval p) f := by
  change P.Visible (fun p => d.W.tr (i.z * p i.leg) f)
  simpa only [Wires.tr, d.W.score.tr_mul _ _ hf] using
    h.unary i.leg (d.W.score.rat_tr i.z hf)

variable [S.sys.Attained]

omit h [d.W.Laws] in
lemma lim {M : Type} (e : (Fin c.n → G.Z) → M)
    {f : ℕ → M → Mor X Y} {g : M → Mor X Y}
    (hf : ∀ n, P.Visible fun p => f n (e p))
    (k : d.W.score.UnifRank f g) : P.Visible fun p => g (e p) :=
  Visible.limit hf fun ε he => (k ε he).mono fun _ ht p =>
    lt_of_eq_of_lt (d.rank _).symm (ht (e p))

variable [D.Laws]

set_option backward.isDefEq.respectTransparency.types false in
lemma expr {f : G.Z → G.Z → Mor X Y} (i j : c.Label) (hf : D.Expr f) :
    P.Visible fun p => f (i.eval p) (j.eval p) := by
  induction hf with
  | left hf => exact h.label _ hf.rat
  | right hf => exact h.label _ hf.rat
  | add _ _ hi hj => exact hi.add hj
  | seq _ _ hi hj => exact hi.seq hj
  | amp _ V _ hi => exact hi.amp V
  | inverse _ l r _ hi =>
    exact hi.inverse (fun _ => l _ _) (fun _ => r _ _)
  | limit _ _ k _ hi =>
    exact lim (fun p => (i.eval p,j.eval p)) hi k
  | @divide X Y Z f a U F q _ _ hu _ _ hq hf ha =>
    rcases h.pattern i j U with pos | off
    · refine ⟨_, (P.image (0 : @Mor C X Y)).congr fun _ =>
        Eventually.of_forall fun m => ?_⟩
      exact (T.i.map_zero X Y).trans (hq.zero _ _ (pos _)).symm
    · refine hf.divide ha fun b => (off b).mono fun m hm => ⟨hq.seq .., ?_⟩
      obtain ⟨e,he,_⟩ := Wires.Denoms.Laws.pole hu _ _ hm
      rw [← he]
      exact ⟨_, e.hom_inv⟩

/-- Every generated operator is visible in an open air panorama,
even before imposing growth bounds. -/
public theorem generated {f : (Fin c.n → G.Z) → Mor X Y}
    (hf : D.Generated c f) : P.Visible f := by
  induction hf with
  | binary hf i j =>
    obtain ⟨V,pos,hf⟩ := hf
    exact Visible.deamp (h.expr i j hf) (pos.trans_eq (d.size V))
  | add _ _ hi hj => exact hi.add hj
  | seq _ _ hi hj => exact hi.seq hj
  | amp _ V _ hi => exact hi.amp V
  | inverse _ l r _ hi => exact hi.inverse l r
  | limit _ _ k _ hi => exact lim id hi k

end OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama.Air
