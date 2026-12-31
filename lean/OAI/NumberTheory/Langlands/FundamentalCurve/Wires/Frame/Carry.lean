module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Safe
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Stage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Ops

/-!
# Carrying a state
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac Classical
open Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {P : Pool W.Live} {M : Type} {m : M → Model k P}

namespace Wires.Frame

variable {B : Stage m} {a : M} {F : W.Frame (m a)} {ok : Allowed W.C}

private theorem pure_env_inj (hp : F.Pure B a ok) {x y}
    (hx : x ∈ B.env) (hy : y ∈ B.env) (h : x a = y a) : x = y := by
  obtain ⟨_,hx⟩ := Stage.mem_env_iff.mp hx
  obtain ⟨_,hy⟩ := Stage.mem_env_iff.mp hy
  exact hp.inj' hx.bg hy.bg h

/-- Lift a commutative representation whose generic values all lift to safe
operators, to an actual state. -/
theorem Pure.toState (hp : F.Pure B a ok)
    {R : Type} [CommRing R] [Algebra k R] (ρ : R →ₐ[k] (m a).R)
    (h : ∀ x, ∃ y ∈ B.env, y a = ρ x) :
    ∃ (T : B.State) (f : R →ₐ[k] T.R), ∀ x, T.values (f x) a = ρ x := by
  choose σ hσ eσ using h
  let r : R →ₐ[k] Families m := {
    toFun := σ
    map_one' := pure_env_inj hp (hσ _) B.env.one_mem (by rw [eσ, map_one]; rfl)
    map_zero' := pure_env_inj hp (hσ _) B.env.zero_mem (by rw [eσ, map_zero]; rfl)
    map_mul' x y := pure_env_inj hp (hσ _) (B.env.mul_mem (hσ _) (hσ _))
      (by rw [eσ, map_mul, Pi.mul_apply, eσ, eσ])
    map_add' x y := pure_env_inj hp (hσ _) (B.env.add_mem (hσ _) (hσ _))
      (by rw [eσ, map_add, Pi.add_apply, eσ, eσ])
    commutes' x := pure_env_inj hp (hσ _) (B.env.algebraMap_mem _)
      (by rw [eσ, ρ.commutes]; rfl)
  }
  have joint : B.Joint (Set.range r) := by
    constructor
    · rintro _ ⟨x,rfl⟩
      exact hσ x
    · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact (Commute.all x y).map r
  exact ⟨joint.span,
    r.codRestrict joint.span.alg (fun x => joint.subset_span (Set.mem_range_self x)), eσ⟩

theorem Pure.canCarry [W.Laws] (hp : F.Pure B a ok) (hint : W.ClearRoom)
    {s : Scores A (m a).R} (hF : F.Good s) (rect : F.Rect) (rot : F.Rotates) :
    F.CanCarry B a := by
  intro S p u z c hc huz fresh blank respect
  let ρ := (Pi.evalAlgHom k _ a).comp S.values
  obtain ⟨τ,hτ⟩ := rect.canReplay hF.toSound ρ (B.rowMove p) u z c huz fresh respect
  have safe {x s} (hx : x ∈ S.word s) :
      ∃ y, B.Safe (z.rows ∪ (s.map p.emb \ u.rows)) y ∧ y a = τ x := by
    obtain ⟨t,hu,ht,hsub⟩ := spectator u (s.map p.emb)
    have hz : Disjoint z.rows t.rows := by
      rw [ht]; refine Disjoint.mono_right Finset.sdiff_subset ?_
      rw [Finset.disjoint_right]
      intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
      exact fresh j
    have hx' := (Stage.Safe.move hx p).mono hsub
    obtain ⟨f,hf⟩ := hF.exists_put (u.pair t hu) (hx'.supp a)
    rw [Pool.Word.rows_pair] at hx'
    rw [← ht, hτ.replay x t hu hz f hf.symm]
    exact hp.safe hint hF.toSound rot hu hz huz
      (inv_pos.mp (hF.pres z).pos) c hc blank hx' hf.symm
  obtain ⟨T,f,hf⟩ := hp.toState τ fun x => by
    obtain ⟨s,hx⟩ := S.cover x
    obtain ⟨_,hy,ey⟩ := safe hx
    exact ⟨_,hy.mem_env,ey⟩
  have uniq x y (hy : y ∈ B.env) (ey : τ x = y a) :
      T.values (f x) = y :=
    pure_env_inj hp (T.safe (f x).property) hy ((hf x).trans ey)
  refine ⟨T,f,?_,?_,?_⟩
  · rw [funext hf]
    exact hτ
  · intro x s hx
    obtain ⟨y,hy,ey⟩ := safe hx
    rw [T.mem_word, uniq _ _ hy.mem_env ey.symm]
    exact hy
  · intro x s hx h
    have e : τ x = B.rowAct p (S.values x) a :=
      hτ.disjoint (Stage.Safe.supp hx a) h
    have moved := Stage.Safe.move hx p
    have h := uniq x _ moved.mem_env e
    exact ⟨h, by rw [T.mem_word, h]; exact moved⟩
